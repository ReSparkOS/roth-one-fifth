import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.SplitIfs

/-!
# Conditional Roth bridge: finite verified core

Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

This file checks finite lemmas used in the conditional bridge. It does not
declare Conjecture H as an axiom or assert the headline theorem. The paper
dependencies and unformalized portions are documented in `lean/README.md`.
-/

open scoped BigOperators Pointwise

namespace ConditionalRoth

/-- Scalar Cauchy–Schwarz from a nonnegative quadratic form. -/
theorem sq_mixed_le_of_quadratic {a b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ a + 2 * b * t + c * t ^ 2) : b ^ 2 ≤ a * c := by
  by_cases hz : c = 0
  · subst c
    by_cases hb : b = 0
    · simp [hb]
    · have ht := h (-(a + 1) / (2 * b))
      have he : a + 2 * b * (-(a + 1) / (2 * b)) + 0 * (-(a + 1) / (2 * b)) ^ 2 = -1 := by
        field_simp [hb] <;> ring
      rw [he] at ht
      norm_num at ht
  · have ht := h (-b / c)
    have he : (a + 2 * b * (-b / c) + c * (-b / c) ^ 2) * c = a * c - b ^ 2 := by
      field_simp [hz] <;> ring
    have hn := mul_nonneg ht hc
    rw [he] at hn
    linarith

section Forms
variable {ι : Type*} [Fintype ι]

/-- Counting-measure pairing. Positive normalization does not change any PSD argument. -/
def form (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (f g : ι → ℝ) : ℝ :=
  ∑ i, f i * (T g) i

def SymmetricForm (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : Prop :=
  ∀ f g, form T f g = form T g f

def NonnegativeForm (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : Prop :=
  ∀ f, 0 ≤ form T f f

private theorem form_add_left (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (f g h : ι → ℝ) :
    form T (f + g) h = form T f h + form T g h := by
  simp [form, add_mul, Finset.sum_add_distrib]

private theorem form_add_right (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (f g h : ι → ℝ) :
    form T f (g + h) = form T f g + form T f h := by
  simp [form, mul_add, Finset.sum_add_distrib]

private theorem form_smul_left (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (a : ℝ) (f g : ι → ℝ) : form T (a • f) g = a * form T f g := by
  simp [form, Finset.mul_sum, mul_assoc]

private theorem form_smul_right (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (a : ℝ) (f g : ι → ℝ) : form T f (a • g) = a * form T f g := by
  simp [form, Finset.mul_sum, mul_left_comm]

private theorem form_id_sub (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (f g : ι → ℝ) :
    form (LinearMap.id - T) f g = form LinearMap.id f g - form T f g := by
  simp [form, mul_sub, Finset.sum_sub_distrib]

theorem form_cauchy_schwarz {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hS : SymmetricForm T) (hP : NonnegativeForm T) (f g : ι → ℝ) :
    form T f g ^ 2 ≤ form T f f * form T g g := by
  apply sq_mixed_le_of_quadratic (hP g)
  intro t
  have ht := hP (f + t • g)
  rw [form_add_left, form_add_right, form_smul_left, form_smul_right,
    form_add_right, form_smul_right, hS g f] at ht
  convert ht using 1 <;> ring

/-- The PSD step in Lemma 7, independent of Fourier analysis.
Here `u` has norm one and `v` is its restriction to the spike. -/
theorem shell_capture {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hS : SymmetricForm T) (hP : NonnegativeForm T)
    (hC : NonnegativeForm (LinearMap.id - T))
    (u v : ι → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (hu : form LinearMap.id u u = 1)
    (hv : form LinearMap.id v v = p)
    (hvu : form LinearMap.id v u = p)
    (hloss : 1 - form T u u ≤ p / 4) :
    p ^ 2 / 4 ≤ form T v v := by
  have hC_S : SymmetricForm (LinearMap.id - T) := by
    intro f g
    rw [form_id_sub, form_id_sub, hS f g]
    simp only [form, LinearMap.id_apply, mul_comm]
  have e0 := hC u
  have e1 := hC v
  rw [form_id_sub, hu] at e0
  rw [form_id_sub, hv] at e1
  have huv0 := hP u
  have hvv0 := hP v
  have hc := form_cauchy_schwarz hC_S hC v u
  rw [form_id_sub, hvu, form_id_sub, hv, form_id_sub, hu] at hc
  have hc' : (p - form T v u) ^ 2 ≤ p ^ 2 / 4 := by
    calc
      _ ≤ (p - form T v v) * (1 - form T u u) := hc
      _ ≤ p * (p / 4) :=
        mul_le_mul (sub_le_self p hvv0) hloss e0 hp
      _ = _ := by ring
  have hmid : p / 2 ≤ form T v u := by
    by_contra! h
    have hab : 0 < (p - form T v u) - p / 2 := by linarith
    have hsum : 0 < (p - form T v u) + p / 2 := by linarith
    nlinarith [mul_pos hab hsum]
  have hs := form_cauchy_schwarz hS hP v u
  calc
    p ^ 2 / 4 = (p / 2) ^ 2 := by ring
    _ ≤ form T v u ^ 2 := by
      exact (sq_le_sq₀ (by linarith) (by linarith)).2 hmid
    _ ≤ form T v v * form T u u := hs
    _ ≤ form T v v * 1 := mul_le_mul_of_nonneg_left (by linarith) hvv0
    _ = _ := mul_one _

/-- Tail-or-return for any symmetric PSD contraction. If the capped part still
transports mass into the spike, then the spike has positive return energy. -/
theorem tail_or_return {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hS : SymmetricForm T) (hP : NonnegativeForm T)
    (hC : NonnegativeForm (LinearMap.id - T))
    (u W : ι → ℝ) (hW : ∀ i, 0 ≤ W i) (hm : (∑ i, W i) ≤ 1)
    (b : ℝ) (hb : 0 ≤ b) :
    (form T u W - form T u (fun i => W i - min (W i) b)) ^ 2
      ≤ b * form T u u := by
  let g : ι → ℝ := fun i => min (W i) b
  let h : ι → ℝ := fun i => W i - g i
  have hsplit : W = g + h := by
    funext i
    change W i = g i + (W i - g i)
    ring
  have he : form T u W - form T u h = form T u g := by
    conv_lhs => rw [hsplit, form_add_right]
    ring
  change (form T u W - form T u h) ^ 2 ≤ b * form T u u
  rw [he]
  have hgn : ∀ i, 0 ≤ g i := fun i => le_min (hW i) hb
  have hgg : form LinearMap.id g g ≤ b := by
    simp only [form, LinearMap.id_apply]
    calc
      _ ≤ ∑ i, b * W i := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul (min_le_right _ _) (min_le_left _ _) (hgn i) hb
      _ = b * ∑ i, W i := (Finset.mul_sum _ _ _).symm
      _ ≤ b * 1 := mul_le_mul_of_nonneg_left hm hb
      _ = b := mul_one _
  have hc := hC g
  rw [form_id_sub] at hc
  calc
    _ ≤ form T u u * form T g g := form_cauchy_schwarz hS hP u g
    _ ≤ form T u u * b := mul_le_mul_of_nonneg_left (by linarith) (hP u)
    _ = _ := mul_comm _ _

end Forms

section FiniteJensen
variable {ι : Type*} [Fintype ι]

/-- The finite weighted Jensen step for the marker comparison. -/
theorem weighted_square_jensen (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * x i) ^ 2 ≤ (∑ i, w i) * (∑ i, w i * (x i)^2) := by
  apply sq_mixed_le_of_quadratic
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  · intro t
    have hs : 0 ≤ ∑ i, w i * (1 + t * x i)^2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    convert hs using 1
    calc
      _ = (∑ i, w i) + (∑ i, (2*t)*(w i*x i)) + (∑ i, t^2*(w i*x i^2)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        ring
      _ = _ := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring

end FiniteJensen



section Marker
variable {Z M : Type*} [Fintype Z] [Fintype M]

/-- The refinement (marker) inequality for finite transcript weights.
The unrefined conditional mean is the total first moment divided by total mass. -/
theorem marker_second_moment (w a : Z → M → ℝ) (hw : ∀ z j, 0 ≤ w z j) :
    (∑ z, (∑ j, w z j * a z j)^2 / (∑ j, w z j))
      ≤ ∑ z, ∑ j, w z j * (a z j)^2 := by
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : (∑ j, w z j) = 0
  · rw [hz, div_zero]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hw z j) (sq_nonneg _))
  · have ht : 0 < ∑ j, w z j :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => hw z j)) (Ne.symm hz)
    apply (div_le_iff₀ ht).2
    simpa only [mul_comm] using weighted_square_jensen (w z) (a z) (hw z)

end Marker

section Posterior
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {r : ℕ}

/-- The feasible origins for a transcript. -/
def posteriorCell (D Y : Finset G) (z : Fin r → G) : Finset G :=
  D.filter (fun s => ∀ i, z i - s ∈ Y)

/-- Every nonempty posterior cell forces each observation into the sumset. -/
theorem posterior_support {D Y : Finset G} {z : Fin r → G}
    (h : (posteriorCell D Y z).Nonempty) (i : Fin r) : z i ∈ D + Y := by
  obtain ⟨s, hs⟩ := h
  simp only [posteriorCell, Finset.mem_filter] at hs
  exact Finset.mem_add.2 ⟨s, hs.1, z i - s, hs.2 i, by abel⟩

/-- Exact posterior mass, zero when there are no feasible origins. -/
noncomputable def posteriorMass (D Y : Finset G) (z : Fin r → G) : ℝ :=
  ((posteriorCell D Y z).card : ℝ) / ((D.card : ℝ) * (Y.card : ℝ)^r)

/-- Tail estimate on the support of the actual transcript law. In the paper,
take `cut = exp(-K)` and substitute the specified value of `K`. -/
theorem posterior_small_cell_bound (D Y : Finset G)
    (hD : D.Nonempty) (hY : Y.Nonempty) (cut : ℝ) (hc : 0 ≤ cut) :
    (∑ z : Fin r → ↥(D + Y), if ((posteriorCell D Y (fun i => (z i : G))).card : ℝ)
        < cut * D.card then posteriorMass D Y (fun i => (z i : G)) else 0)
      ≤ cut * (((D + Y).card : ℝ) / (Y.card : ℝ))^r := by
  have hd : 0 < (D.card : ℝ) := by exact_mod_cast hD.card_pos
  have hy : 0 < (Y.card : ℝ) := by exact_mod_cast hY.card_pos
  calc
    _ ≤ ∑ _z : Fin r → ↥(D + Y), cut / (Y.card : ℝ)^r := by
      apply Finset.sum_le_sum
      intro z _
      split_ifs with h
      · unfold posteriorMass
        calc
          _ ≤ (cut * (D.card : ℝ)) / ((D.card : ℝ) * (Y.card : ℝ)^r) :=
            div_le_div_of_nonneg_right h.le (by positivity)
          _ = _ := by field_simp
      · positivity
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp [Fintype.card_coe, Nat.cast_pow, div_pow]
      ring

/-- The exponential normalization in the posterior tail bound. -/
theorem posterior_rate_cancel (a : ℝ) (ha : 0 < a) (u : ℝ) (r : ℕ) :
    Real.exp (-((r : ℝ) * Real.log a + u)) * a^r = Real.exp (-u) := by
  have hpow : Real.exp ((r : ℝ) * Real.log a) = a^r := by
    rw [Real.exp_nat_mul, Real.exp_log ha]
  calc
    _ = Real.exp (-((r : ℝ) * Real.log a + u)) *
          Real.exp ((r : ℝ) * Real.log a) := by rw [hpow]
    _ = _ := by rw [← Real.exp_add]; congr 1 <;> ring

end Posterior


section Witness
variable {G : Type*} [AddCommGroup G]

/-- Reparameterize an ordered pair of representations by the collision shift.
The resulting subtype consists of pairs (first representative, shift). -/
def collisionEquiv (A X : Set G) (z : G) :
    {x : G // x ∈ X ∧ z - x ∈ A} × {x : G // x ∈ X ∧ z - x ∈ A} ≃
      {xa : G × G // xa.1 ∈ X ∧ xa.1 + xa.2 ∈ X ∧
        z - xa.1 ∈ A ∧ z - xa.1 - xa.2 ∈ A} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨x, hx, hzx⟩, ⟨y, hy, hzy⟩⟩
    refine ⟨(x,y-x), hx, ?_, hzx, ?_⟩
    · change x + (y - x) ∈ X
      convert hy using 1 <;> abel
    · change z - x - (y - x) ∈ A
      convert hzy using 1 <;> abel
  · rintro ⟨⟨x,a⟩, hx, hxa, hzx, hzxa⟩
    refine ⟨⟨x,hx,hzx⟩,⟨x+a,hxa,?_⟩⟩
    convert hzxa using 1 <;> abel
  · rintro ⟨⟨x, hx, hzx⟩, ⟨y, hy, hzy⟩⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change x + (y - x) = y
      abel
  · rintro ⟨⟨x,a⟩, hx, hxa, hzx, hzxa⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change x + a - x = a
      abel

end Witness

end ConditionalRoth
