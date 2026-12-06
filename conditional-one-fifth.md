     5|# Conditional Theorem: Ordinary Global Conjecture H Implies $r_3(n) \le n \exp\!\big(-c(\log n / \log\log n)^{1/5}\big)$
     6|
     7|**Status.** This is a **conditional** proof. Hypothesis **(H)** (uniform-set global Conjecture H on odd cyclic groups) is open. Every step of the implication below is self-contained on top of Raghavan (`arXiv:2603.27045v3`, Section 4 and Appendix A) and Fei (`arXiv:2611.38354v1`, Definition 2.3).
     8|
     9|## Main Statement
    10|
    11|**Theorem (Conditional $1/5$ Roth Bound).** Suppose there exists an absolute constant $C_H \ge 1$ such that for every odd finite cyclic group $G = \mathbb{Z}/N\mathbb{Z}$, every pair of nonempty subsets $P, Y \subseteq G$, and every integer $r \ge 1$,
    12|$$
    13|1 - \left\langle \sqrt{\mu_P * \mu_Y},\; T_{D(\mu_Y, r)} \sqrt{\mu_P * \mu_Y} \right\rangle
    14|\;\le\;
    15|\frac{C_H}{r} \log \frac{|G|}{|P|}.
    16|\tag{H}
    17|$$
    18|Then there exists $c = c(C_H) > 0$ (with $c = \Omega(C_H^{-1/5})$) such that for all sufficiently large $n$, every 3-AP-free subset $A \subseteq \{1, \dots, n\}$ satisfies
    19|$$
    20||A| \;\le\; n \exp\!\left[-c\left(\frac{\log n}{\log\log n}\right)^{1/5}\right].
    21|$$
    22|
    23|---
    24|
    25|## 0. Conventions and Preliminaries
    26|
    27|Let $G = \mathbb{Z}/N\mathbb{Z}$ with $N \ge 1$ odd. All expectations, inner products, and $L^p$ norms on $G$ use normalized counting measure:
    28|$$
    29|\langle f, g \rangle = \frac{1}{|G|} \sum_{x \in G} f(x)\,\overline{g(x)},
    30|\qquad
    31|(f * g)(x) = \frac{1}{|G|} \sum_{y \in G} f(y)\,g(x - y),
    32|\qquad
    33|(f \circ g)(x) = \frac{1}{|G|} \sum_{y \in G} f(y)\,g(y + x).
    34|$$
    35|For a nonempty set $E \subseteq G$, its normalized indicator density is $\mu_E(x) := \frac{|G|}{|E|} \mathbf{1}_E(x)$, with $\mathbb{E}_G[\mu_E] = 1$. Its Fourier transform is $\widehat{f}(\chi) := \frac{1}{|G|}\sum_{x \in G} f(x)\,\overline{\chi(x)}$ for $\chi \in \widehat{G}$, so $\widehat{f * g} = \widehat{f}\widehat{g}$ and $\widehat{f \circ g}(\chi) = \overline{\widehat{f}(\chi)}\,\widehat{g}(\chi)$ (with $\widehat{\mu_E}(\chi) = \mathbb{E}_{x \sim U_E}[\overline{\chi(x)}]$). For a probability measure $\nu$ on $G$, define $(T_\nu f)(x) := \mathbb{E}_{h \sim \nu}[f(x - h)]$.
    36|
    37|**Posterior difference kernel $D(\mu_Y, r)$** (Fei, `arXiv:2611.38354v1`, Definition 2.3, p. 7). Given nonempty $Y \subseteq G$ and $r \ge 1$, sample $S \sim U_G$ and $Y_1, \dots, Y_r \stackrel{\text{i.i.d.}}{\sim} U_Y$ independently, set $Z_i = S + Y_i$, and draw $S'$ independently from the conditional distribution of $S$ given $Z = (Z_1, \dots, Z_r)$. Then $D(\mu_Y, r)$ is the law of $S' - S$.
    38|
    39|**Bohr sets** (Raghavan, `arXiv:2603.27045v3`, Appendix A, pp. 21–22). For $\Lambda \subseteq \widehat{G}$ and $\rho \ge 0$, $B(\Lambda, \rho) := \{x \in G : |1 - \chi(x)| \le \rho\ \forall \chi \in \Lambda\}$, with $\operatorname{rank}(B) = |\Lambda|$ and $\operatorname{rad}(B) = \rho$. Dilates are $B_\delta := B(\Lambda, \delta\rho)$. A Bohr set $B$ of rank $d \ge 1$ is *regular* (Definition A.2, p. 21) if for all $|\kappa| \le 1/(100d)$, $(1 - 100d|\kappa|)|B| \le |B_{1+\kappa}| \le (1 + 100d|\kappa|)|B|$. We write $B' \subseteq_r B$ (Definition 4.1, p. 10) if $B'$ is regular and $B' = B_\delta$ for some $\delta \in [r/2, r]$. We use the following results from Raghavan Appendix A:
    40|- **Lemma A.3 (p. 21):** For any Bohr set $B$, there exists $\kappa \in [1/2, 1]$ such that $B_\kappa$ is regular.
    41|- **Proposition A.4 (p. 21):** For any Bohr set $B$ of rank $d$ and $\rho \in (0, 1)$, $|B_\rho| \ge (\rho/4)^d |B|$. In particular, since $B(\Lambda, 2) = G$, any Bohr set of rank $d$ and radius $\rho \in (0, 2)$ satisfies $|B(\Lambda, \rho)| / |G| \ge (\rho/8)^d$.
    42|- **Lemma A.5 (p. 22):** If $B$ is a regular Bohr set of rank $d$, $\rho, \delta > 0$ with $\rho + \delta < 1/(100d)$, and $\mu$ is a probability measure supported on $B_\rho$, then $\|\mu_{B_{1+\delta}} * \mu - \mu_{B_{1+\delta}}\|_1 \le 200(\rho + \delta)d$.
    43|- **Lemma A.6 (p. 22):** If $B$ is a regular Bohr set of rank $d$, $L \ge 1$ is an integer, and $\nu$ is a probability measure supported on $L B_\rho$ with $\rho \le 1/(100Ld)$, then $1_B \le 1_{B_{1+L\rho}} * \nu$ and $\mu_B \le 2\,\mu_{B_{1+L\rho}} * \nu$.
    44|
    45|---
    46|
    47|## 1. Local vs. Global Posterior Comparison
    48|
    49|Let $D, Y \subseteq G$ be nonempty and $r \ge 1$. For the **local prior** $J_0 \sim U_D$ and independent $Y_1, \dots, Y_r \stackrel{\text{i.i.d.}}{\sim} U_Y$, set $Z^{(0)}_i := J_0 + Y_i$. Given $z = (z_1, \dots, z_r) \in G^r$, the posterior of $J_0$ given $Z^{(0)} = z$ is uniform on the **posterior cell**
    50|$$
    51|Q_z \;:=\; D \cap \bigcap_{i=1}^r (z_i - Y),
    52|\qquad\text{with}\qquad
    53|\Pr(Z^{(0)} = z) = \frac{|Q_z|}{|D|\,|Y|^r}.
    54|$$
    55|Let $J_0'$ be an independent draw from the same conditional law given $Z^{(0)}$, and let $\nu = \nu(D, Y, r)$ denote the law of $J_0' - J_0$. Then $T_\nu = \mathbb{E}_z[\mu_{Q_z} \circ \mu_{Q_z}]$ is a symmetric, positive semidefinite contraction on $L^2(G)$: for every $v : G \to \mathbb{R}$,
    56|$$
    57|0 \;\le\; \langle v, T_\nu v \rangle = \mathbb{E}_z\big[\|\mu_{Q_z} * v\|_2^2\big] \;\le\; \|v\|_2^2.
    58|$$
    59|
    60|**Lemma 1 (Marker Comparison: Local Loss $\le$ Global Loss).** For every nonempty $D, Y \subseteq G$, every $r \ge 1$, and every real function $v : G \to \mathbb{R}$,
    61|$$
    62|\langle v, T_{D(\mu_Y, r)} v \rangle \;\le\; \langle v, T_{\nu(D, Y, r)} v \rangle.
    63|$$
    64|In particular, writing $\mathcal{H}_\nu(P, Y) := 1 - \langle \sqrt{\mu_P * \mu_Y}, T_\nu \sqrt{\mu_P * \mu_Y} \rangle$, we have $\mathcal{H}_{\nu(D,Y,r)}(P, Y) \le \mathcal{H}_{D(\mu_Y, r)}(P, Y)$.
    65|
    66|*Proof.* Sample $S \sim U_G$, $J_0 \sim U_D$, and $Y_1, \dots, Y_r \stackrel{\text{i.i.d.}}{\sim} U_Y$ independently. Set $Z_i := S + Y_i$ and define the marker $M := S - J_0$. Because $S \sim U_G$ is independent of $(J_0, Y^r)$, $M$ is uniform on $G$ and independent of $(J_0, Y^r)$. Moreover, $Z_i - M = J_0 + Y_i = Z^{(0)}_i$. Let $S'$ be an independent draw from the conditional law of $S$ given $(Z, M)$; then $S' = M + J_0'$ where $(J_0, J_0')$ are conditionally i.i.d. given $Z^{(0)}$ and independent of $M$. Averaging over $M \sim U_G$ first gives
    67|$$
    68|\mathbb{E}\big[(\mathbb{E}[v(S) \mid Z, M])^2\big]
    69|= \mathbb{E}[v(M + J_0)\,v(M + J_0')]
    70|= \mathbb{E}_{J_0, J_0'}\big[\mathbb{E}_{x \sim U_G}[v(x)\,v(x + J_0' - J_0)]\big]
    71|= \langle v, T_\nu v \rangle.
    72|$$
    73|Similarly, $\mathbb{E}[(\mathbb{E}[v(S) \mid Z])^2] = \langle v, T_{D(\mu_Y, r)} v \rangle$. By the tower property and conditional Jensen's inequality for $t \mapsto t^2$,
    74|$$
    75|\langle v, T_{D(\mu_Y, r)} v \rangle
    76|= \mathbb{E}\big[(\mathbb{E}[\mathbb{E}[v(S) \mid Z, M] \mid Z])^2\big]
    77|\le \mathbb{E}\big[(\mathbb{E}[v(S) \mid Z, M])^2\big]
    78|= \langle v, T_\nu v \rangle. \qquad \square
    79|$$
    80|
    81|---
    82|
    83|## 2. Random Copies Remove the Ambient Entropy Charge
    84|
    85|**Lemma 2 (Localized Loss Bound from Global (H)).** Assume **(H)**. Let $P, Y, H_0, D \subseteq G$ be nonempty with $P + Y \subseteq H_0$, and let $\nu = \nu(D, Y, r)$. Then
    86|$$
    87|\mathcal{H}_\nu(P, Y) \;\le\; \frac{4 C_H}{3 r} \log \frac{17 |H_0|}{|P|}.
    88|\tag{1}
    89|$$
    90|
    91|*Proof.* Set $k := \max\!\big(1, \lfloor |G| / (8 |H_0|) \rfloor\big)$. Draw $t_1, \dots, t_k \stackrel{\text{i.i.d.}}{\sim} U_G$ and define the random **set** $P^* := \bigcup_{i=1}^k (P + t_i)$. Write $F := \mu_P * \mu_Y$ and $F^* := \mu_{P^*} * \mu_Y$. Since $\nu$ is symmetric and $\mathbb{E}_G[F^*] = 1$,
    92|$$
    93|\mathcal{H}_\nu(P^*, Y) = \frac{1}{2}\,\mathbb{E}_{h \sim \nu}\,\mathbb{E}_{x \sim U_G}\big[\big(\sqrt{F^*(x)} - \sqrt{F^*(x+h)}\big)^2\big].
    94|$$
    95|For each $i \in \{1, \dots, k\}$ and $(x, h) \in G^2$, define the event
    96|$$
    97|E_i(x, h) := \big\{x \in (H_0 + t_i) \cup (H_0 + t_i - h)\big\}
    98|\;\cap\;
    99|\bigcap_{j \ne i} \big\{x \notin H_0 + t_j \text{ and } x + h \notin H_0 + t_j\big\}.
   100|$$
   101|Observe:
   102|1. For fixed $(x, h)$ and fixed $(t_1, \dots, t_k)$, at most one $i$ satisfies $E_i(x, h)$: if $E_{i'}(x, h)$ holds, then $x \in H_0 + t_{i'}$ or $x + h \in H_0 + t_{i'}$, which forbids $E_i(x, h)$ for every $i \ne i'$.
   103|2. On $E_i(x, h)$, since $P + Y \subseteq H_0$, no $j \ne i$ has $(x - Y) \cap (P + t_j) \ne \emptyset$ or $(x + h - Y) \cap (P + t_j) \ne \emptyset$. Hence $(1_{P^*} * 1_Y)(x) = (1_P * 1_Y)(x - t_i)$ and $(1_{P^*} * 1_Y)(x + h) = (1_P * 1_Y)(x + h - t_i)$, so $F^*(x) = \frac{|P|}{|P^*|} F(x - t_i)$ and $F^*(x+h) = \frac{|P|}{|P^*|} F(x+h - t_i)$.
   104|3. Always $|P^*| \le k |P|$, so $|P|/|P^*| \ge 1/k$. Also $\sqrt{F(x - t_i)} - \sqrt{F(x + h - t_i)} = 0$ outside $(H_0 + t_i) \cup (H_0 + t_i - h)$.
   105|4. Conditional on $t_i$, by the union bound over $j \ne i$,
   106|   $$
   107|   \Pr_{t_{-i}}\!\left(\bigcap_{j \ne i} \{x \notin H_0 + t_j \text{ and } x + h \notin H_0 + t_j\}\right)
   108|   \ge 1 - (k - 1)\frac{2|H_0|}{|G|}
   109|   \ge \frac{3}{4}
   110|   $$
   111|   (for $k = 1$, the probability is $1 \ge 3/4$; for $k \ge 2$, $k \le |G|/(8|H_0|)$ gives $2(k-1)|H_0|/|G| < 1/4$).
   112|
   113|Taking expectations over $(t_1, \dots, t_k)$ and summing over $i = 1, \dots, k$ therefore yields
   114|$$
   115|\mathbb{E}[\mathcal{H}_\nu(P^*, Y)] \;\ge\; \frac{3}{4} \cdot \frac{1}{k} \cdot k \, \mathcal{H}_\nu(P, Y) \;=\; \frac{3}{4}\,\mathcal{H}_\nu(P, Y).
   116|$$
   117|
   118|For the entropy bound, let $m(x) := \sum_{i=1}^k \mathbf{1}_{x \in P + t_i}$. Then $\sum_{x \in G} m(x) = k |P|$ and $\operatorname{supp}(m) = P^*$. By Cauchy–Schwarz,
   119|$$
   120|(k |P|)^2 = \left(\sum_{x \in P^*} m(x)\right)^2 \le |P^*| \sum_{x \in G} m(x)^2
   121|\implies
   122|\frac{|G|}{|P^*|} \le \frac{|G|}{(k |P|)^2} \sum_{x \in G} m(x)^2.
   123|$$
   124|Since $\mathbb{E}[\sum_{x \in G} m(x)^2] = \sum_{i=1}^k |P| + \sum_{i \ne j} \frac{|P|^2}{|G|} = k|P| + k(k-1)\frac{|P|^2}{|G|}$, we get
   125|$$
   126|\mathbb{E}\!\left[\frac{|G|}{|P^*|}\right] \le \frac{|G|}{k|P|} + \frac{k-1}{k} \le \frac{|G|}{k|P|} + 1.
   127|$$
   128|By Jensen's inequality ($\mathbb{E}[\log X] \le \log \mathbb{E}[X]$):
   129|- If $|G| < 8 |H_0|$, then $k = 1$ and $\frac{|G|}{k|P|} + 1 < \frac{8|H_0|}{|P|} + 1 \le \frac{9|H_0|}{|P|} \le \frac{17|H_0|}{|P|}$.
   130|- If $|G| \ge 8 |H_0|$, then $\lfloor x \rfloor \ge x/2$ for all $x \ge 1$ gives $k \ge |G|/(16|H_0|)$, so $\frac{|G|}{k|P|} + 1 \le \frac{16|H_0|}{|P|} + 1 \le \frac{17|H_0|}{|P|}$ (since $|P| \le |H_0|$).
   131|
   132|Thus $\mathbb{E}[\log(|G|/|P^*|)] \le \log(17|H_0|/|P|)$. Applying Lemma 1 and **(H)** pointwise to $P^*$ and taking expectations gives
   133|$$
   134|\frac{3}{4}\,\mathcal{H}_\nu(P, Y)
   135|\le \mathbb{E}[\mathcal{H}_\nu(P^*, Y)]
   136|\le \mathbb{E}[\mathcal{H}_{D(\mu_Y, r)}(P^*, Y)]
   137|\le \frac{C_H}{r}\,\mathbb{E}\!\left[\log\frac{|G|}{|P^*|}\right]
   138|\le \frac{C_H}{r}\log\frac{17|H_0|}{|P|}. \qquad \square
   139|$$
   140|
   141|---
   142|
   143|## 3. Posterior Cell Tail Bound and Self-Contained Relative Chang
   144|
   145|**Lemma 3 (Small-Cell Tail Bound).** For nonempty $D, Y \subseteq G$, $r \ge 1$, and $u > 0$, set
   146|$$
   147|K \;:=\; r \log\frac{|D + Y|}{|Y|} + u.
   148|\tag{2}
   149|$$
   150|Then $\Pr(|Q_{Z^{(0)}}| < e^{-K} |D|) \le e^{-u}$.
   151|
   152|*Proof.* Every $z \in G^r$ with $Q_z \ne \emptyset$ satisfies $z_i \in D + Y$ for all $i \in \{1, \dots, r\}$, so there are at most $|D + Y|^r$ such tuples. Hence
   153|$$
   154|\Pr(|Q_{Z^{(0)}}| < e^{-K}|D|)
   155|= \sum_{z \in (D+Y)^r :\, |Q_z| < e^{-K}|D|} \frac{|Q_z|}{|D|\,|Y|^r}
   156|\le |D + Y|^r \cdot \frac{e^{-K}|D|}{|D|\,|Y|^r}
   157|= e^{-K}\left(\frac{|D+Y|}{|Y|}\right)^r
   158|= e^{-u}. \qquad \square
   159|$$
   160|
   161|**Lemma 4 (Self-Contained Relative Chang for a Sub-Bohr Set).** Let $D = B(\Lambda_D, \rho_D)$ be a regular Bohr set of rank $d \ge 1$ and radius $\rho_D \in (0, 2]$. Let $Q \subseteq D$ be nonempty with $|Q| \ge e^{-K} |D|$ ($K \ge 0$), and let $\eta, \tau \in (0, 1]$. Define $\Delta_\eta(Q) := \{\chi \in \widehat{G} : |\widehat{\mu_Q}(\chi)| \ge \eta\}$. Then there exists a regular Bohr set $B^* \subseteq D$ such that:
   162|1. $\operatorname{rank}(B^*) \le d + \lfloor 4(K + \log 4) / \eta^2 \rfloor$,
   163|2. $\operatorname{rad}(B^*) \ge \dfrac{\tau \eta^2}{640{,}000\, d^2 (4K + 4\log 4 + 2\eta^2)}\,\rho_D$,
   164|3. $|1 - \chi(t)| \le \tau$ for every $\chi \in \Delta_\eta(Q)$ and every $t \in B^*$.
   165|
   166|*Proof.* Set $R_0 := \lceil 4(K + \log 4)/\eta^2 \rceil + 1$. By Raghavan Lemma A.3, choose a regular dilate $D_1 = D_{\delta_1}$ with $\delta_1 \in [\frac{1}{400 R_0 d}, \frac{1}{200 R_0 d}]$. Let $\mu_* := \mu_{D_1}^{(2 R_0)}$ be the $(2 R_0)$-fold convolution of $\mu_{D_1}$; its support lies in $(2 R_0) D_1$ and $2 R_0 \delta_1 \le 1/(100 d)$. By Raghavan Lemma A.6 (with $L = 2 R_0$), $\mu_D \le 2\,\mu_{D^+} * \mu_*$ where $D^+ := D_{1 + 2 R_0 \delta_1}$.
   167|
   168|Call a finite set $\Lambda = \{\gamma_1, \dots, \gamma_m\} \subseteq \Delta_\eta(Q)$ *$(D_1, 1/2)$-dissociated* if $|\widehat{\mu_{D_1}}(\sum_{j=1}^m \varepsilon_j \gamma_j)| < 1/2$ for every nonzero $\varepsilon \in \{-1, 0, 1\}^m \setminus \{0\}$. We claim every $(D_1, 1/2)$-dissociated subset $\Lambda \subseteq \Delta_\eta(Q)$ has size $m \le 4(K + \log 4)/\eta^2 < R_0$. Indeed, passing to a subset if needed, assume $m \le R_0$. For each $j \in \{1, \dots, m\}$, set $c_j := \overline{\widehat{\mu_Q}(\gamma_j)}$ (so $|c_j| \in [\eta, 1]$ and $\mathbb{E}_{x \sim U_Q}[\operatorname{Re}(c_j \gamma_j(x))] = |c_j|^2$), and let $E := \sum_{j=1}^m |c_j|^2 \ge m\eta^2$.
   169|
   170|For every $u \in [-1/2, 1/2]$, we have $e^{u - u^2} \le 1 + u$ (the derivative of $\log(1+u) - u + u^2$ is $u(1+2u)/(1+u)$, which is $\le 0$ on $[-1/2, 0]$ and $\ge 0$ on $[0, 1/2]$, vanishing at $u = 0$). Applying this to $u_j(x) := \frac{1}{2}\operatorname{Re}(c_j \gamma_j(x)) \in [-1/2, 1/2]$ (noting $u_j(x)^2 \le \frac{1}{4}|c_j|^2$) and multiplying over $j = 1, \dots, m$ yields
   171|$$
   172|\exp\!\left(\sum_{j=1}^m \frac{1}{2}\operatorname{Re}(c_j \gamma_j(x)) - \frac{1}{4} E\right)
   173|\;\le\;
   174|\prod_{j=1}^m \left(1 + \frac{1}{2}\operatorname{Re}(c_j \gamma_j(x))\right)
   175|\;=\; 1 + \sum_{\varepsilon \in \{-1,0,1\}^m \setminus \{0\}} a_\varepsilon\,\chi_\varepsilon(x)
   176|\;=:\; \Phi(x) \ge 0,
   177|$$
   178|where $\chi_\varepsilon := \sum_j \varepsilon_j \gamma_j$ and $\sum_{\varepsilon \ne 0} |a_\varepsilon| = \prod_{j=1}^m (1 + \frac{1}{2}|c_j|) - 1 \le e^{m/2} \le e^{R_0/2}$. Since $\Phi \ge 0$, $\mu_D \le 2\,\mu_{D^+} * \mu_*$, $|\widehat{\mu_{D^+}}(\chi_\varepsilon)| \le 1$, and $|\widehat{\mu_*}(\chi_\varepsilon)| = |\widehat{\mu_{D_1}}(\chi_\varepsilon)|^{2 R_0} < 4^{-R_0}$ for all $\varepsilon \ne 0$,
   179|$$
   180|\mathbb{E}_{x \sim U_D}[\Phi(x)]
   181|\le 2\left(1 + \sum_{\varepsilon \ne 0} |a_\varepsilon|\,4^{-R_0}\right)
   182|\le 2\left(1 + \left(\frac{\sqrt{e}}{4}\right)^{R_0}\right)
   183|< 4.
   184|$$
   185|Applying Jensen's inequality on $Q \subseteq D$ to $X(x) := \sum_{j=1}^m \frac{1}{2}\operatorname{Re}(c_j\gamma_j(x)) - \frac{1}{4}E$ (whose $U_Q$-mean is $\frac{1}{2}E - \frac{1}{4}E = \frac{1}{4}E$),
   186|$$
   187|\exp\!\left(\frac{1}{4} E\right) \le \mathbb{E}_{x \sim U_Q}[e^{X(x)}] \le \frac{|D|}{|Q|}\,\mathbb{E}_{x \sim U_D}[\Phi(x)] \le 4 e^K.
   188|$$
   189|Taking logarithms gives $\frac{1}{4} m \eta^2 \le \frac{1}{4} E \le K + \log 4$, hence $m \le 4(K + \log 4)/\eta^2 < R_0$.
   190|
   191|Now fix a maximal $(D_1, 1/2)$-dissociated set $\Lambda = \{\gamma_1, \dots, \gamma_m\} \subseteq \Delta_\eta(Q)$, so $m \le \lfloor 4(K + \log 4)/\eta^2 \rfloor \le R_0 - 1$. By maximality (and symmetry $|\widehat{\mu_{D_1}}(-\xi)| = |\widehat{\mu_{D_1}}(\xi)|$), every $\gamma \in \Delta_\eta(Q)$ admits a decomposition
   192|$$
   193|\gamma = \sum_{j=1}^m \varepsilon_j \gamma_j + \xi, \qquad \varepsilon_j \in \{-1, 0, 1\}, \qquad |\widehat{\mu_{D_1}}(\xi)| \ge \frac{1}{2}.
   194|$$
   195|Set $\delta_2 := \tau/(800 d)$ and $D_2 := (D_1)_{\delta_2}$. For any $t \in D_2$, Raghavan Lemma A.5 (with $B = D_1$, $\delta = 0$, $\rho = \delta_2 < 1/(100d)$, and point mass $\delta_t$) gives
   196|$$
   197||1 - \xi(t)|\,|\widehat{\mu_{D_1}}(\xi)| = \big|\mathbb{E}_{y \in D_1}[\xi(y) - \xi(y+t)]\big| \le \|\mu_{D_1} - \mu_{D_1} * \delta_{-t}\|_1 \le 200\delta_2 d = \frac{\tau}{4},
   198|$$
   199|so $|1 - \xi(t)| \le \tau/2$. Define $\rho_0^* := \operatorname{rad}(D_2) = \delta_2 \delta_1 \rho_D$. Since $\rho_D \le 2$, $d \ge 1$, and $R_0 > m$,
   200|$$
   201|\rho_0^* \le \frac{\tau}{800 d}\cdot \frac{1}{200 R_0 d}\cdot 2 < \frac{\tau}{2\max(1, m)}.
   202|$$
   203|By Raghavan Lemma A.3, pick $\kappa \in [1/2, 1]$ so that $B^* := B(\Lambda_D \cup \Lambda, \kappa\rho_0^*)$ is regular. Then $B^* \subseteq D_2 \subseteq D$, $\operatorname{rank}(B^*) \le d + m$,
   204|$$
   205|\operatorname{rad}(B^*) \ge \frac{1}{2}\delta_2\delta_1 \rho_D \ge \frac{\tau}{640{,}000\, R_0 d^2}\rho_D \ge \frac{\tau \eta^2}{640{,}000\, d^2 (4K + 4\log 4 + 2\eta^2)}\rho_D,
   206|$$
   207|and for every $\gamma \in \Delta_\eta(Q)$ and $t \in B^*$,
   208|$$
   209||1 - \gamma(t)| \le |1 - \xi(t)| + \sum_{j=1}^m |1 - \gamma_j(t)| \le \frac{\tau}{2} + m\rho_0^* \le \tau. \qquad \square
   210|$$
   211|
   212|---
   213|
   214|## 4. Preparatory Sift and the Low-Height Branch
   215|
   216|Let $B_{\mathrm{par}}$ be a regular Bohr set of rank $d \ge 1$ and radius $\rho_{\mathrm{par}} \in (0, 1]$, and let $A_{\mathrm{par}} \subseteq B_{\mathrm{par}}$ have relative density $\alpha_0 := |A_{\mathrm{par}}|/|B_{\mathrm{par}}| > 0$. Set $L_0 := \max(2, \log(1/\alpha_0))$. Let $c_{\mathrm{rag}} = 1/(2^{13} \cdot 100)$ be the constant from Raghavan Section 4 (p. 10), and choose regular $B_1 \subseteq_{c_{\mathrm{rag}}/d} B_{\mathrm{par}}$ and $B_2 \subseteq_{c_{\mathrm{rag}}/(2d)} B_1$.
   217|
   218|Run the preparatory steps of Raghavan Proposition 4.2 (using Lemma A.8 at $\epsilon = 2^{-13}$, Lemma 4.4 on $(B_1, 2\cdot B_2, 2\cdot((A_{\mathrm{par}}+y)\cap B_2))$, and Lemma 4.5; `arXiv:2603.27045v3`, pp. 11–13, 19–20, 23). Then one of the following holds:
   219|- **(P1) Many progressions:** $A_{\mathrm{par}}$ contains at least $\frac{1}{4}\alpha_0^3 |G|^2 \mu(B_1)\mu(B_2)$ three-term arithmetic progressions.
   220|- **(P2) Easy density increment:** There is a regular Bohr set $B' \in \{B_1, B_2, 2\cdot B_2\}$ (same rank $d$, radius $\ge \frac{c_{\mathrm{rag}}^2}{8d^2}\rho_{\mathrm{par}}$) and $x \in G$ such that $|(A_{\mathrm{par}} + x)\cap B'|/|B'| \ge (1 + 2^{-12})\alpha_0$.
   221|- **(P3) Sifted correlation data:** There exist a translate $y \in G$, setting $B := B_1$, $\beta := |B|/|G|$, $A := (A_{\mathrm{par}} + y) \cap B$ of relative density $\alpha := |A|/|B| \ge (1 - 2^{-11})\alpha_0$ (with $L := \max(2, \log(1/\alpha)) = O(L_0)$), a parameter $\sigma' \in [1 + 2^{-7}, \alpha^{-1}]$, regular Bohr sets $B_5, B_6$ of rank $d$ with $B_6 \subseteq_{c_{\mathrm{rag}}/d} B_5 \subseteq_{c_{\mathrm{rag}}/d} B$ (with $\operatorname{rad}(B_6) \ge \exp(-O((1+\log\sigma')\log(2+d)))\rho_{\mathrm{par}}$ and $|B + B_5| \le 2|B|$), a translate $t_0 \in G$, and subsets $A_1 \subseteq B_5$, $A_2 \subseteq B_6 + t_0$ of relative densities $\ge \alpha^{O(L)} = e^{-O(L^2)}$ such that
   222|  $$
   223|  \langle \mu_A * \mu_{A_1}, \mu_A * \mu_{A_2} \rangle = \langle \mu_A \circ \mu_A, \mu_{A_1} \circ \mu_{A_2} \rangle \ge (1 - 2^{-10})(1 - 2^{-12})\sigma'/\beta,
   224|  $$
   225|  and $\langle \mu_A \circ \mu_A, \mu_{A_i} \circ \mu_{A_i} \rangle \le 2^8 \sigma'/\beta$ for $i \in \{1, 2\}$.
   226|
   227|Assume **(P3)**. By Cauchy–Schwarz, $\max_{i=1,2} \|\mu_A * \mu_{A_i}\|_2^2 \ge (1-2^{-10})(1-2^{-12})\sigma'/\beta$. Choose the maximizing side (recentering $A_2 - t_0 \subseteq B_6$ if $i = 2$, which leaves $\|\mu_A * \mu_{A_i}\|_2^2$ unchanged) to obtain a regular host $C \in \{B_5, B_6\}$ (rank $d$, $|B + C| \le 2|B|$) and $X \subseteq C$ of relative density $\xi := |X|/|C| \ge e^{-O(L^2)}$ such that, putting
   228|$$
   229|F := \mu_A * \mu_X, \qquad \sigma := \|F\|_2^2, \qquad s := \beta\sigma,
   230|$$
   231|we have $(1 - 2^{-10})(1 - 2^{-12})\sigma' \le s \le \min(2^8\sigma', \alpha^{-1})$. In particular, $s \ge (1 - 2^{-10})(1 - 2^{-12})(1 + 2^{-7}) > 1.0065$, $1 + \log\sigma' = \Theta(1 + \log s)$, and $\operatorname{rad}(C) \ge \exp(-O((1+\log s)\log(2+d)))\rho_{\mathrm{par}}$.
   232|
   233|**Fixed non-circular absolute constants.** Fix in strict order:
   234|$$
   235|\delta := 2^{-17}, \qquad \theta_0 := \frac{\delta}{2} = 2^{-18}, \qquad \gamma_0 := \frac{\theta_0}{32} = 2^{-23}, \qquad M_0 := \frac{16}{\gamma_0} = 2^{27}.
   236|$$
   237|Set $M := \max(M_0, s)$, $U := \{x \in G : \beta F(x) \ge M\}$, and $\theta := \frac{1}{\sigma}\mathbb{E}_G[F^2 \mathbf{1}_U] \in [0, 1]$. Note $M/s \le M_0$ always.
   238|
   239|**Lemma 5 (Low-Height Branch, $\theta < \theta_0$).** Assume **(H)**, **(P3)**, and $\theta < \theta_0$. Then there exist a regular Bohr set $B^* \subseteq C$ and a translate $x^* \in G$ such that:
   240|- $\operatorname{rank}(B^*) \le d + O(C_H L^3)$,
   241|- $\operatorname{rad}(B^*) \ge \exp\!\big(-O((1 + \log s)\log(2 + d + C_H L))\big)\,\rho_{\mathrm{par}}$,
   242|- $|(A_{\mathrm{par}} + x^*) \cap B^*| / |B^*| \ge g \alpha_0$, with $g \ge 1.006$ and $\log g \ge c_1 (1 + \log s)$ for an absolute $c_1 > 0$.
   243|
   244|*Proof.* Choose a regular Bohr dilate $D \subseteq_{1/(100d)} C$ (Raghavan Lemma A.3), so $|D + C| \le 2|C|$. Let $\nu = \nu(D, X, r)$ with $r \ge 1$ to be chosen. Apply Lemma 2 with $P = A$, $Y = X$, $H_0 = B + C$ (since $A + X \subseteq B + C$ and $|B+C| \le 2|B|$):
   245|$$
   246|\mathcal{H}_\nu(A, X) \le \frac{4 C_H}{3 r}\log\frac{34|B|}{|A|} = \frac{4 C_H}{3 r}\log\frac{34}{\alpha} = O\!\left(\frac{C_H L}{r}\right).
   247|$$
   248|Set $E_{\mathrm{av}} := \|\sqrt{F} - \sqrt{T_\nu F}\|_2^2$. By concavity of $\sqrt{\cdot}$, $\sqrt{T_\nu F} \ge T_\nu \sqrt{F}$ pointwise, so
   249|$$
   250|E_{\mathrm{av}} = 2\big(1 - \langle \sqrt{F}, \sqrt{T_\nu F} \rangle\big) \le 2\big(1 - \langle \sqrt{F}, T_\nu \sqrt{F} \rangle\big) = 2\,\mathcal{H}_\nu(A, X).
   251|$$
   252|On $U^c$, only points with $F > T_\nu F$ contribute positively to $F(F - T_\nu F)$, and at such points $F(F - T_\nu F) = F(\sqrt{F} + \sqrt{T_\nu F})(\sqrt{F} - \sqrt{T_\nu F}) \le 2 F^{3/2}|\sqrt{F} - \sqrt{T_\nu F}|$. Also $\mathbb{E}_G[F^3 \mathbf{1}_{U^c}] \le (M/\beta)\sigma$. Hence Cauchy–Schwarz gives
   253|$$
   254|(1 - \theta)\sigma - \langle F, T_\nu F \rangle
   255|\le \mathbb{E}_G\big[F(F - T_\nu F)\mathbf{1}_{U^c \cap \{F > T_\nu F\}}\big]
   256|\le 2\sqrt{(M/\beta)\sigma E_{\mathrm{av}}}
   257|= 2\sigma\sqrt{(M/s) E_{\mathrm{av}}}.
   258|$$
   259|Since $M/s \le M_0$ and $\theta < \theta_0 = \delta/2$, choosing $r := \lceil C_1 M_0 C_H L / \delta^2 \rceil = O(C_H L)$ (for a large absolute $C_1$) makes $2\sqrt{(M/s) E_{\mathrm{av}}} \le \delta/2$, whence $\langle F, T_\nu F \rangle \ge (1 - \delta)\sigma$.
   260|
   261|Apply Lemma 3 to $(D, X, r)$ with $u := \log(1/\delta)$, giving $K = r\log(|D+X|/|X|) + \log(1/\delta) \le r\log(2/\xi) + \log(1/\delta) = O(C_H L^3)$ and $\Pr(|Q_{Z^{(0)}}| < e^{-K}|D|) \le \delta$. Since $\langle F, (\mu_{Q_z} \circ \mu_{Q_z}) * F \rangle = \|F * \mu_{Q_z}\|_2^2 \le \sigma$ for every $z$, there exists a good cell $Q_z \subseteq D$ with $|Q_z| \ge e^{-K}|D|$ and $\|F * \mu_{Q_z}\|_2^2 \ge (1 - 2\delta)\sigma$.
   262|
   263|Apply Lemma 4 to $Q_z \subseteq D$ with $\tau := \delta/2$ and $\eta := \sqrt{\delta}/2$ to obtain a regular Bohr child $B^* \subseteq D$ of rank $\le d + O(C_H L^3)$ and radius $\ge \Omega(\frac{\tau \eta^2}{d^2(K+1)})\operatorname{rad}(D)$ satisfying $|1 - \chi(t)| \le \tau$ for all $\chi \in \Delta_\eta(Q_z), t \in B^*$. Thus $|1 - \widehat{\mu_{B^*}}(\chi)| \le \tau$ on $\Delta_\eta(Q_z)$, while $|\widehat{\mu_{Q_z}}(\chi)|^2 < \eta^2$ and $|1 - \widehat{\mu_{B^*}}(\chi)| \le 2$ outside $\Delta_\eta(Q_z)$. By Plancherel,
   264|$$
   265|\big|\langle F * \mu_{Q_z},\, F * \mu_{Q_z} - F * \mu_{Q_z} * \mu_{B^*} \rangle\big|
   266|= \left|\sum_{\chi \in \widehat{G}} |\widehat{F}(\chi)|^2\,|\widehat{\mu_{Q_z}}(\chi)|^2\,\big(1 - \widehat{\mu_{B^*}}(\chi)\big)\right|
   267|\le (\tau + 2\eta^2)\sigma = \delta\sigma.
   268|$$
   269|Therefore, writing $\nu_z := \mu_{Q_z} \circ \mu_{Q_z}$ (a probability density) and using symmetry of $B^*$ plus Young's inequality ($\|F * \mu_{B^*}\|_\infty = \|(\mu_A * \mu_{B^*}) * \mu_X\|_\infty \le \|\mu_A * \mu_{B^*}\|_\infty$),
   270|$$
   271|(1 - 3\delta)\sigma
   272|\le \langle F * \mu_{Q_z},\, F * \mu_{Q_z} * \mu_{B^*} \rangle
   273|= \langle F * \mu_{B^*},\, \nu_z * F \rangle
   274|\le \|F * \mu_{B^*}\|_\infty\,\|\nu_z * F\|_1
   275|\le \|\mu_A * \mu_{B^*}\|_\infty.
   276|$$
   277|Pick $x_0 \in G$ attaining $\|\mu_A * \mu_{B^*}\|_\infty$. Because $A = (A_{\mathrm{par}} + y) \cap B$, $|A| = \alpha\beta |G|$, and $-B^* = B^*$,
   278|$$
   279|\frac{|(A_{\mathrm{par}} + y - x_0) \cap B^*|}{|B^*|}
   280|\ge \alpha\beta\,(\mu_A * \mu_{B^*})(x_0)
   281|\ge (1 - 3\delta) s \alpha
   282|\ge (1 - 3\delta)(1 - 2^{-11}) s \alpha_0.
   283|$$
   284|Since $s \ge (1 - 2^{-10})(1 - 2^{-12})(1 + 2^{-7})$ and $\delta = 2^{-17}$, the gain $g := (1 - 3\delta)(1 - 2^{-11})s$ satisfies $g \ge 1.006$ and $\log g \ge c_1(1 + \log s)$ for an absolute $c_1 > 0$. Finally, $\operatorname{rad}(B^*)/\operatorname{rad}(C) \ge (2 + d + C_H L^3)^{-O(1)} = \exp(-O(\log(2+d+C_H L)))$, which combines with $\operatorname{rad}(C)/\rho_{\mathrm{par}} \ge \exp(-O((1+\log s)\log(2+d)))$. $\qquad \square$
   285|
   286|---
   287|
   288|## 5. High-Height Witness Selection and Slice Localization ($\theta \ge \theta_0$)
   289|
   290|Assume **(P3)** and $\theta \ge \theta_0$. Set $C^+ := C_{1 + 1/(100d)}$, so $|C^+| \le 2|C|$ by regularity of $C$. By Raghavan Lemma A.3, choose regular $E \subseteq_{1/(100d)} C$ and regular $D \subseteq_{1/(100d)} E$. By the triangle inequality on Bohr sets and regularity,
   291|$$
   292|C + E \subseteq C^+, \qquad |B + E| \le |B + C| \le 2|B|, \qquad |E + D| \le 2|E|.
   293|$$
   294|For each $a \in G$, define
   295|$$
   296|P_a := X \cap (X - a), \qquad Y_a := A \cap (A + a), \qquad H_a := C^+ \cap (C^+ - a).
   297|$$
   298|
   299|**Lemma 6 (Localized High-Height Witness).** Under **(P3)** and $\theta \ge \theta_0$, there exist $a, t \in G$ such that, setting $Y_t := Y_a \cap (t + E)$ and $W := \mu_{P_a} * \mu_{Y_t}$:
   300|1. $P_a + Y_t \subseteq t + H_a$,
   301|2. $p := \mathbb{E}_G[W \mathbf{1}_U] \ge \theta / 4 \ge \theta_0 / 4$,
   302|3. $\log(17 |t + H_a| / |P_a|) = O(L^2)$,
   303|4. $|Y_t| / |E| \ge e^{-O(L)}$ and $\log(|D + Y_t| / |Y_t|) = O(L)$.
   304|
   305|*Proof.* Expanding $F(z)^2 = \frac{|G|^2}{|A|^2|X|^2}\sum_{x_1, x_2 \in X,\, y_1, y_2 \in A} \mathbf{1}_{x_1+y_1 = x_2+y_2 = z}$ and grouping by $a := x_2 - x_1 = y_1 - y_2$ (so $x_1 \in P_a$, $y_1 \in Y_a$, $x_1 + y_1 = z$) gives
   306|$$
   307|F(z)^2 = \frac{|G|}{|A|^2|X|^2}\sum_{a \in G} |P_a|\,|Y_a|\,(\mu_{P_a} * \mu_{Y_a})(z),
   308|\qquad
   309|\sum_{a \in G} |P_a|\,|Y_a| = \frac{|A|^2|X|^2\sigma}{|G|}.
   310|$$
   311|Thus $F^2/\sigma = \sum_{a \in G} w(a)(\mu_{P_a} * \mu_{Y_a})$ with probability weights $w(a) := \frac{|G|\,|P_a|\,|Y_a|}{|A|^2|X|^2\sigma}$, and $\sum_a w(a) \mathbb{E}_G[(\mu_{P_a}*\mu_{Y_a})\mathbf{1}_U] = \theta$. Put $c_2 := 1/20$. Using $\sum_a |P_a| = |X|^2$, $|A| = \alpha\beta|G|$, and $\beta\sigma = s > 1$:
   312|$$
   313|\sum_{|Y_a| < c_2 \theta \alpha |A|} w(a)
   314|< \frac{|G|\,c_2\theta\alpha|A|}{|A|^2|X|^2\sigma}\sum_a |P_a|
   315|= \frac{c_2\theta}{s}
   316|< \frac{\theta}{20}.
   317|$$
   318|Similarly, using $|Y_a| \le |A|$, $\sum_a |H_a| = |C^+|^2 \le 4|C|^2$, and $\xi = |X|/|C|$:
   319|$$
   320|\sum_{|P_a| < c_2 \theta \alpha \xi^2 |H_a|} w(a)
   321|< \frac{|G|\,c_2\theta\alpha\xi^2 |A|}{|A|^2|X|^2\sigma}\sum_a |H_a|
   322|= \frac{c_2\theta}{s}\cdot \frac{|C^+|^2}{|C|^2}
   323|\le \frac{4 c_2 \theta}{s}
   324|< \frac{\theta}{5}.
   325|$$
   326|Because $\mathbb{E}_G[(\mu_{P_a}*\mu_{Y_a})\mathbf{1}_U] \le 1$, discarding both bad sets of $a$ leaves total contribution $> \theta - \frac{1}{4}\theta = \frac{3}{4}\theta > \frac{1}{2}\theta$, so there exists $a \in G$ satisfying $|Y_a| \ge c_2\theta\alpha|A|$, $|P_a| \ge c_2\theta\alpha\xi^2|H_a|$, and $\mathbb{E}_G[(\mu_{P_a}*\mu_{Y_a})\mathbf{1}_U] \ge \theta/2$.
   327|
   328|Now slice $Y_a$ by translates of $E$: for each $t \in G$, let $Y_t := Y_a \cap (t + E)$ and $q(t) := |Y_t|/(|E|\,|Y_a|)$. Since each $y \in Y_a$ lies in $t + E$ for exactly $|E|$ values of $t$ (as $-E = E$), $\sum_t q(t) = 1$ and $\mu_{Y_a} = \sum_t q(t)\mu_{Y_t}$ identically. Every $t$ with $Y_t \ne \emptyset$ lies in $Y_a - E \subseteq B + E$, of size at most $2|B|$. Hence
   329|$$
   330|\sum_{t :\, |Y_t| < \frac{\theta}{16}\frac{|E|\,|Y_a|}{|B|}} q(t)
   331|< |B + E|\cdot \frac{\theta}{16|B|}
   332|\le \frac{\theta}{8}.
   333|$$
   334|Since $\sum_t q(t)\,\mathbb{E}_G[(\mu_{P_a}*\mu_{Y_t})\mathbf{1}_U] = \mathbb{E}_G[(\mu_{P_a}*\mu_{Y_a})\mathbf{1}_U] \ge \theta/2$, some surviving $t$ satisfies both $p := \mathbb{E}_G[W \mathbf{1}_U] \ge \frac{3}{8}\theta \ge \theta/4$ and $|Y_t| \ge \frac{\theta}{16}|E|\frac{|Y_a|}{|B|} \ge \frac{c_2\theta_0^2}{16}\alpha^2 |E| = e^{-O(L)}|E|$.
   335|
   336|Finally, check the inclusions and entropy bounds:
   337|- If $x \in P_a \subseteq C \cap (C - a)$ and $y = t + e \in Y_t \subseteq t + E$, then $x + e \in (C + E) \cap (C + E - a) \subseteq C^+ \cap (C^+ - a) = H_a$, so $x + y \in t + H_a$. This proves (1).
   338|- $|t + H_a| / |P_a| = |H_a| / |P_a| \le (c_2 \theta_0 \alpha \xi^2)^{-1} = e^{O(L^2)}$, proving (3).
   339|- Since $Y_t \subseteq t + E$, $|D + Y_t| \le |D + E| \le 2|E|$, so $|D + Y_t| / |Y_t| \le 2|E|/|Y_t| = e^{O(L)}$, proving (4). $\qquad \square$
   340|
   341|---
   342|
   343|## 6. Positive Spike Extraction from a Single Good Cell
   344|
   345|**Lemma 7 (High-Height Branch, $\theta \ge \theta_0$).** Assume **(H)**, **(P3)**, and $\theta \ge \theta_0$. Then there exist a regular Bohr set $B^* \subseteq D$ and a translate $x^* \in G$ such that:
   346|- $\operatorname{rank}(B^*) \le d + O(C_H L^3)$,
   347|- $\operatorname{rad}(B^*) \ge \exp\!\big(-O((1 + \log s)\log(2 + d + C_H L))\big)\,\rho_{\mathrm{par}}$,
   348|- $|(A_{\mathrm{par}} + x^*) \cap B^*| / |B^*| \ge g \alpha_0$, with $g \ge 3$ and $\log g \ge c_3 (1 + \log s)$ for an absolute $c_3 > 0$.
   349|
   350|*Proof.* Let $a, t, P_a, Y_t, W, p$ be given by Lemma 6, and let $\nu := \nu(D, Y_t, r)$. By Lemma 2 applied to $(P_a, Y_t, t + H_a)$ and Lemma 6(3), $\mathcal{H}_\nu(P_a, Y_t) \le O(C_H L^2 / r)$. Choose $r := \lceil C_2 C_H L^2 / \theta_0 \rceil = O(C_H L^2)$ so that $\mathcal{H}_\nu(P_a, Y_t) \le \theta_0 / 16 \le p / 4$.
   351|
   352|Set $u := \sqrt{W}$ ($\|u\|_2 = 1$) and $v := \mathbf{1}_U u$ ($\|v\|_2^2 = p$, $\langle v, u \rangle = p$). Because $0 \preceq T_\nu \preceq I$, both $I - T_\nu$ and $T_\nu$ are positive semidefinite:
   353|1. By Cauchy–Schwarz for $I - T_\nu$:
   354|   $$
   355|   p - \langle v, T_\nu u \rangle = \langle v, (I - T_\nu) u \rangle \le \langle v, (I - T_\nu) v \rangle^{1/2}\,\langle u, (I - T_\nu) u \rangle^{1/2} \le \sqrt{p \cdot (p/4)} = \frac{p}{2},
   356|   $$
   357|   hence $\langle v, T_\nu u \rangle \ge p/2$.
   358|2. By Cauchy–Schwarz for $T_\nu$:
   359|   $$
   360|   \frac{p^2}{4} \le \langle v, T_\nu u \rangle^2 \le \langle v, T_\nu v \rangle\,\langle u, T_\nu u \rangle \le \langle v, T_\nu v \rangle.
   361|   $$
   362|
   363|Put $v_0 := v / \sqrt{p}$ ($\|v_0\|_2 = 1$, supported on $U$), so $\langle v_0, T_\nu v_0 \rangle \ge p/4 \ge \theta_0/16$. Apply Lemma 3 to $(D, Y_t, r)$ with $u_{\mathrm{tail}} := \log(32/\theta_0)$: by Lemma 6(4),
   364|$$
   365|K = r\log\frac{|D + Y_t|}{|Y_t|} + \log\frac{32}{\theta_0} = O(C_H L^2) \cdot O(L) + O(1) = O(C_H L^3),
   366|$$
   367|and $\Pr(|Q_{Z^{(0)}}| < e^{-K}|D|) \le \theta_0/32$. Since every cell satisfies $0 \le \|v_0 * \mu_{Q_z}\|_2^2 \le 1$, there exists a good cell $Q_z \subseteq D$ with $|Q_z| \ge e^{-K}|D|$ and
   368|$$
   369|\langle v_0, (\mu_{Q_z} \circ \mu_{Q_z}) * v_0 \rangle = \|v_0 * \mu_{Q_z}\|_2^2 \ge \frac{\theta_0}{16} - \frac{\theta_0}{32} = \frac{\theta_0}{32} = \gamma_0.
   370|$$
   371|
   372|Let $\Gamma := \{\chi \in \widehat{G} : |\widehat{\mu_{Q_z}}(\chi)|^2 \ge \gamma_0/2\} = \Delta_{\eta_0}(Q_z)$ with $\eta_0 := \sqrt{\gamma_0/2}$. Let $w := \sum_{\chi \in \Gamma} \widehat{v_0}(\chi)\,\chi$ be the orthogonal Fourier projection of $v_0$ onto $\Gamma$, and set $a_0 := \|w\|_2^2$. By Plancherel,
   373|$$
   374|\gamma_0 \le \sum_{\chi \in \Gamma} |\widehat{v_0}(\chi)|^2 + \frac{\gamma_0}{2}\sum_{\chi \notin \Gamma} |\widehat{v_0}(\chi)|^2 \le a_0 + \frac{\gamma_0}{2}
   375|\implies a_0 \ge \frac{\gamma_0}{2}.
   376|$$
   377|Since $w$ is an orthogonal projection of $v_0$ and $\operatorname{supp}(v_0) \subseteq U$ with $\|v_0\|_2 = 1$, Cauchy–Schwarz gives
   378|$$
   379|a_0 = \langle v_0, w \rangle = \mathbb{E}_G[v_0 \overline{w}\,\mathbf{1}_U] \le \|v_0\|_2\,\big(\mathbb{E}_G[|w|^2\mathbf{1}_U]\big)^{1/2}
   380|\implies \mathbb{E}_G[|w|^2\mathbf{1}_U] \ge a_0^2.
   381|$$
   382|Define the nonnegative probability density $g_0 := |w|^2 / a_0$, so $\mathbb{E}_G[g_0] = 1$ and $\mathbb{E}_G[g_0 \mathbf{1}_U] \ge a_0 \ge \gamma_0/2$.
   383|
   384|Apply Lemma 4 to $Q_z \subseteq D$ with $\eta = \eta_0$ and $\tau := \gamma_0/8$ to obtain a regular Bohr child $B^* \subseteq D$ of rank $\le d + O(C_H L^3)$ and radius $\ge \Omega(\frac{\tau\eta_0^2}{d^2(K+1)})\operatorname{rad}(D)$ satisfying $|1 - \chi(h)| \le \tau$ for all $\chi \in \Gamma$ and $h \in B^*$. For any $h \in B^*$, Plancherel gives $\|w - \tau_h w\|_2 \le \tau \sqrt{a_0}$, and Cauchy–Schwarz gives
   385|$$
   386|\|g_0 - \tau_h g_0\|_1
   387|= \frac{1}{a_0}\mathbb{E}_G\big[\big||w|^2 - |\tau_h w|^2\big|\big]
   388|\le \frac{1}{a_0}\|w - \tau_h w\|_2\,(\|w\|_2 + \|\tau_h w\|_2)
   389|\le 2\tau = \frac{\gamma_0}{4}.
   390|$$
   391|Averaging over $h \in B^*$ yields $\|g_0 - g_0 * \mu_{B^*}\|_1 \le \gamma_0/4$, so $\mathbb{E}_G[(g_0 * \mu_{B^*})\mathbf{1}_U] \ge \gamma_0/2 - \gamma_0/4 = \gamma_0/4$.
   392|
   393|Pair $g_0 * \mu_{B^*} \ge 0$ with the **original** density $F = \mu_A * \mu_X \ge (M/\beta)\mathbf{1}_U$. Using symmetry of $B^*$, $\|g_0\|_1 = 1$, and Young's inequality:
   394|$$
   395|\frac{\gamma_0}{4}\cdot \frac{M}{\beta}
   396|\le \langle F,\, g_0 * \mu_{B^*} \rangle
   397|= \langle F * \mu_{B^*},\, g_0 \rangle
   398|\le \|F * \mu_{B^*}\|_\infty
   399|\le \|\mu_A * \mu_{B^*}\|_\infty.
   400|$$
   401|As in Lemma 5, selecting $x_0 \in G$ attaining $\|\mu_A * \mu_{B^*}\|_\infty$ yields
   402|$$
   403|\frac{|(A_{\mathrm{par}} + y - x_0) \cap B^*|}{|B^*|}
   404|\ge \alpha\beta\|\mu_A * \mu_{B^*}\|_\infty
   405|\ge \frac{\gamma_0}{4}(1 - 2^{-11}) M \alpha_0.
   406|$$
   407|Set $g := \frac{\gamma_0}{4}(1 - 2^{-11}) M$. Since $M = \max(M_0, s)$ and $M_0 = 16/\gamma_0$, we have $g \ge 4(1 - 2^{-11}) > 3$. Moreover, for $s \le M_0$, $\log g \ge \frac{\log 3}{1 + \log M_0}(1 + \log s)$; for $s > M_0$, $g \ge \frac{3}{M_0} s$ and $t \mapsto \frac{\log(3t)}{1 + \log(M_0 t)}$ is increasing on $[1, \infty)$, so $\log g \ge \frac{\log 3}{1 + \log M_0}(1 + \log s)$ for all $s \ge 1$. Finally, the two downward dilations $C \to E \to D$ plus Lemma 4 lose a factor $(2 + d + C_H L^3)^{-O(1)}$, giving $\operatorname{rad}(B^*) \ge \exp(-O((1+\log s)\log(2+d+C_H L)))\rho_{\mathrm{par}}$. $\qquad \square$
   408|
   409|---
   410|
   411|## 7. Density-Increment Iteration and Final Bound
   412|
   413|**Proposition 8 (Single-Round Dichotomy).** Assume **(H)**. Let $B$ be a regular Bohr set of rank $d \ge 1$ and radius $\rho \in (0, 1]$, let $A \subseteq B$ have relative density $\alpha > 0$ with $L := \max(2, \log(1/\alpha))$, and let $B_1 \subseteq_{c_{\mathrm{rag}}/d} B$, $B_2 \subseteq_{c_{\mathrm{rag}}/(2d)} B_1$. Then either:
   414|1. $A$ contains at least $\frac{1}{4}\alpha^3 |G|^2 \mu(B_1)\mu(B_2)$ three-term arithmetic progressions, or
   415|2. There exist $g \in [1 + 2^{-12}, \alpha^{-1}]$, a regular Bohr set $B^*$ of rank at most $d + C_3 C_H L^3$ and radius at least $\exp(-C_3 (\log g)\log(2 + d + C_H L))\,\rho$, and $x^* \in G$ such that $|(A + x^*) \cap B^*|/|B^*| \ge g\alpha$ (where $C_3 > 0$ is an absolute constant).
   416|
   417|*Proof.* Combine **(P1)**, **(P2)**, Lemma 5 (low-height), and Lemma 7 (high-height), noting that in **(P2)** we have $g = 1 + 2^{-12}$, added rank $0$, and radius loss $\frac{c_{\mathrm{rag}}^2}{8d^2}$, and in Lemmas 5 and 7 we have $\log g = \Omega(1 + \log s)$. $\qquad \square$
   418|
   419|**Proof of the Main Conditional Theorem.** Let $A_0 \subseteq \{1, \dots, n\}$ be 3-AP-free ($n \ge 2$). Set $N := 2n + 1$ (odd) and embed $A_0$ into $G := \mathbb{Z}/N\mathbb{Z}$. For any $x, y, z \in \{1, \dots, n\}$, $|x + z - 2y| \le 2n - 2 < N$, so $x + z \equiv 2y \pmod N \iff x + z = 2y$ in $\mathbb{Z}$; thus $A_0 \subseteq G$ has only the $|A_0|$ trivial progressions $x = y = z$.
   420|
   421|Let $\alpha_0 := |A_0|/N$ and $L_0 := \max(2, \log(1/\alpha_0))$. Represent $G = B(\{0\}, 1)$ as a regular Bohr set $B^{(0)}$ of rank $d_0 = 1$ and radius $\rho_0 = 1$. Let $J \ge 0$ be maximal such that there exist regular Bohr sets $B^{(0)}, B^{(1)}, \dots, B^{(J)}$ (ranks $d_j$, radii $\rho_j$), translates $x_0 = 0, x_1, \dots, x_J$, and gains $g_1, \dots, g_J \ge 1 + 2^{-12}$ with:
   422|- $A^{(j)} := (A^{(j-1)} + x_j) \cap B^{(j)}$ has relative density $\alpha_j \ge g_j \alpha_{j-1}$ in $B^{(j)}$ (with $A^{(0)} = A_0$),
   423|- $d_j \le d_{j-1} + C_3 C_H L_0^3$,
   424|- $\rho_j \ge \exp(-C_3 (\log g_j)\log(2 + d_{j-1} + C_H L_0))\,\rho_{j-1}$.
   425|
   426|Since $\alpha_J \le 1$, $\prod_{j=1}^J g_j \le \alpha_0^{-1}$, so $\sum_{j=1}^J \log g_j \le L_0$ and $J \le L_0 / \log(1 + 2^{-12}) = O(L_0)$. Therefore:
   427|$$
   428|d_J \le 1 + J \cdot C_3 C_H L_0^3 = O(C_H L_0^4),
   429|\qquad
   430|\log\frac{1}{\rho_J} \le \sum_{j=1}^J C_3 (\log g_j)\log(2 + d_J + C_H L_0) = O\big(L_0\log(2 + C_H L_0)\big).
   431|$$
   432|Apply Proposition 8 to $A^{(J)} \subseteq B^{(J)}$ with regular $B' \subseteq_{c_{\mathrm{rag}}/d_J} B^{(J)}$ and $B'' \subseteq_{c_{\mathrm{rag}}/(2d_J)} B'$. By maximality of $J$, Alternative (2) cannot hold (note $\alpha_J \ge \alpha_0 \implies L_J \le L_0$). Hence Alternative (1) holds, and because $A^{(J)}$ is a translate-subset of $A_0$, $A_0$ has at least $\frac{1}{4}\alpha_J^3 N^2 \mu(B')\mu(B'') \ge \frac{1}{4}\alpha_0^3 N^2 \mu(B')\mu(B'')$ three-term progressions.
   433|
   434|Both $B'$ and $B''$ have rank $d_J = O(C_H L_0^4)$ and radius at least $\frac{c_{\mathrm{rag}}^2}{8 d_J^2}\rho_J = \exp(-O(L_0\log(2 + C_H L_0)))$. By Raghavan Proposition A.4,
   435|$$
   436|\mu(B')\,\mu(B'') \ge \left(\frac{\operatorname{rad}(B'')}{8}\right)^{2 d_J} = \exp\!\Big(-O\big(C_H L_0^5 \log(2 + C_H L_0)\big)\Big).
   437|$$
   438|Comparing against the trivial progression count $\alpha_0 N$ gives
   439|$$
   440|\frac{1}{4}\alpha_0^3 N^2 \mu(B')\mu(B'') \le \alpha_0 N
   441|\implies
   442|\log N \le O\big(C_H L_0^5 \log(2 + C_H L_0)\big).
   443|$$
   444|For $n$ sufficiently large (depending on $C_H$), $L_0 \le \log N$ implies $\log(2 + C_H L_0) = O_{C_H}(\log\log N)$, so $L_0^5 \ge c' \frac{\log N}{\log\log N}$ with $c' = \Omega(C_H^{-1})$. Hence $|A_0| = \alpha_0 N \le (2n+1)\exp(-c(\frac{\log n}{\log\log n})^{1/5})$, which after adjusting $c = \Omega(C_H^{-1/5})$ for large $n$ yields $|A_0| \le n\exp(-c(\frac{\log n}{\log\log n})^{1/5})$. $\qquad \square$
   445|
   446|---
