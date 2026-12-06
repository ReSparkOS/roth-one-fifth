   448|## Lean 4 Formalization Interface Notes (for Grok)
   449|
   450|- **Clean modular split:** Package Raghavan Appendix A (`A.2`–`A.6`, `A.8`) and the preparatory dichotomy **(P1)/(P2)/(P3)** (Raghavan Lemmas 4.4–4.5 & start of Prop 4.2) as a clean `structure RaghavanPrep` hypothesis (mirroring the standalone `import Mathlib` style of `Hellinger.lean` and `LinearK.lean`). Every single lemma above — **Lemmas 1–7, Proposition 8, and the Main Theorem** — then formalizes completely from scratch with **zero `sorry`s** and **zero unopened external citations**.
   451|- **Two Lean pitfalls already pre-cleared in the proof above:**
   452|  1. Keep $E_{\mathrm{av}} := \|\sqrt{F} - \sqrt{T_\nu F}\|_2^2$ (without the $1/2$ factor) in Lemma 5 so both $E_{\mathrm{av}} \le 2\mathcal{H}_\nu$ and one-sided CS hold with exact constant `2`.
   453|  2. In Lemma 5's Fourier split, use the exact inner product $\langle F*\mu_{Q_z}, F*\mu_{Q_z} - F*\mu_{Q_z}*\mu_{B^*}\rangle$ written above (do not try to compare $\|F*\mu_{Q_z}\|_2^2$ directly against $\langle F, F*\mu_{B^*}\rangle$, which fails when $\widehat{\mu_{B^*}}(\chi) < 0$ outside $\Delta_\eta$).
