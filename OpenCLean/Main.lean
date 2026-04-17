import Mathlib
import Architect

set_option linter.all false
set_option maxHeartbeats 0

open Filter Topology

@[blueprint "def:poly-w"
  (statement := /-- Fix a positive integer $d$ and a function
    $w : \mathbb{N} \to \mathbb{N}$, interpreted as a tuple of
    non-negative integers $\mathbf{w} = (w_0, w_1, \dots, w_{d-1})$
    via its values on $\{0, 1, \dots, d - 1\}$. Writing
    $W \coloneq \max\{w_0, \dots, w_{d-1}\}$, the weighted polynomial
    $P_{\mathbf{w}} : \mathbb{R} \to \mathbb{R}$ is defined by
    $$ P_{\mathbf{w}}(x) \coloneq (x - 1)\sum_{j=0}^{d-1} w_j\, x^j - W\, x^{d-1}. $$
    When $d = 0$ the sum is empty and we interpret $W = 0$, so
    $P_{\mathbf{w}}(x) = 0$ as a degenerate boundary case. -/)
  (title := /-- The weighted polynomial $P_{\mathbf{w}}$. -/)
  (latexEnv := "definition")]
noncomputable def poly_w (d : ℕ) (w : ℕ → ℕ) : ℝ → ℝ := fun x =>
  (x - 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * x ^ j)
    - ((Finset.range d).sup w : ℕ) * x ^ (d - 1)

@[blueprint "lem:hypothesis-strengthening"
  (statement := /-- Let $\{a_n\}_{n=1}^{\infty}$ be a sequence of positive integers,
    and let $\vartheta, \theta \in \mathbb{R}$ satisfy $\vartheta > \theta > 1$.
    Assume there exists a real number $\kappa > 1$ such that
    $\kappa \le a_n^{1/\vartheta^{\,n}}$ for all sufficiently large $n$
    (this is equivalent to $\liminf_{n \to \infty} a_n^{1/\vartheta^{\,n}} > 1$).
    Then $\displaystyle\lim_{n \to \infty} a_n^{1/\theta^{\,n}} = \infty$. -/)
  (proof := /-- Taking logarithms in the hypothesis, there exist $\kappa > 1$ and
    $N_0 \in \mathbb{N}$ such that $\log a_n \ge \vartheta^{\,n} \log \kappa$ for all
    $n \ge N_0$. For any such $n$,
    $$ \frac{\log a_n}{\theta^{\,n}} \;\ge\; \Bigl(\frac{\vartheta}{\theta}\Bigr)^{\!n} \log \kappa. $$
    Because $\vartheta/\theta > 1$ and $\log \kappa > 0$, the right-hand side tends to
    $+\infty$ as $n \to \infty$. Exponentiating,
    $a_n^{1/\theta^{\,n}} = \exp\!\bigl(\log a_n / \theta^{\,n}\bigr) \to \infty$,
    which is the claim. -/)
  (title := /-- Strengthening the growth hypothesis from liminf to lim. -/)
  (latexEnv := "lemma")]
lemma hypothesis_strengthening
    (a : ℕ → ℕ) (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (ϑ θ : ℝ) (hθ : 1 < θ) (hθϑ : θ < ϑ)
    (h : ∃ κ : ℝ, 1 < κ ∧ ∀ᶠ n in Filter.atTop,
        κ ≤ (a n : ℝ) ^ ((1 : ℝ) / ϑ ^ n)) :
    Filter.Tendsto (fun n => (a n : ℝ) ^ ((1 : ℝ) / θ ^ n))
      Filter.atTop Filter.atTop := by sorry

@[blueprint "lem:mahler-criterion"
  (statement := /-- Let $\{z_n\}_{n=1}^{\infty}$ be a sequence of non-negative rational
    numbers, and set $S \coloneq \sum_{n=1}^{\infty} z_n$. Assume that
    $S < \infty$ (that is, the series is summable in $\mathbb{R}$) and that
    $z_n > 0$ for infinitely many $n \in \mathbb{N}$. Let $\{D_N\}_{N=1}^{\infty}$ be
    a sequence of positive integers such that $D_N \sum_{n=1}^{N} z_n \in \mathbb{Z}$ for
    every $N \in \mathbb{N}$. If
    $$ \liminf_{N \to \infty} D_N\!\left(S - \sum_{n=1}^{N} z_n\right) \le 0, $$
    then $S$ is irrational. -/)
  (proof := /-- This is the classical irrationality criterion attributed to
    Mahler (going back to Fourier's proof of the irrationality of $e$). We argue
    by contraposition: suppose that $S = p/q$ with $p, q \in \mathbb{Z}$, $q \ge 1$
    in lowest terms. For each $N \ge 1$, the quantity
    $$ D_N\!\left(S - \sum_{n=1}^N z_n\right) \;=\; D_N S - D_N \sum_{n=1}^N z_n $$
    is a non-negative rational because $z_n \ge 0$ and the tail sum $S - \sum_{n\le N} z_n$
    is non-negative. Its denominator divides $q$ (since $D_N \sum_{n\le N} z_n \in \mathbb{Z}$
    and $D_N S = D_N p/q$). Moreover, because $z_n > 0$ for infinitely many $n$, the tail
    sum is strictly positive for every $N$, so the rational is strictly positive; hence
    it is at least $1/q > 0$. Therefore
    $\liminf_{N \to \infty} D_N\!\left(S - \sum_{n \le N} z_n\right) \ge 1/q > 0$,
    contradicting the hypothesis. -/)
  (title := /-- Mahler–Fourier irrationality criterion. -/)
  (latexEnv := "lemma")]
lemma mahler_criterion
    (z : ℕ → ℚ) (hz_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ z n)
    (hz_summable : Summable (fun n : ℕ => (z n : ℝ)))
    (hz_freq_pos : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < z n)
    (D : ℕ → ℕ) (hD_pos : ∀ N : ℕ, 1 ≤ N → 0 < D N)
    (hD_int : ∀ N : ℕ, 1 ≤ N → ∃ m : ℤ,
        ((D N : ℚ) * ∑ n ∈ Finset.Icc 1 N, z n) = (m : ℚ))
    (h_liminf : Filter.liminf
        (fun N : ℕ => (D N : ℝ) *
          ((∑' n : ℕ, (z n : ℝ)) - ∑ n ∈ Finset.Icc 1 N, (z n : ℝ)))
        Filter.atTop ≤ 0) :
    Irrational (∑' n : ℕ, (z n : ℝ)) := by sorry

@[blueprint "lem:borel-peaks"
  (statement := /-- Let $\{\delta_n\}_{n=1}^{\infty}$ and $\{\mu_n\}_{n=1}^{\infty}$
    be sequences of positive real numbers. Assume that
    $\sum_{n=1}^{\infty} \delta_n < \infty$ and that
    $\limsup_{n \to \infty} \mu_n = \infty$, in the sense that for every
    $M \in \mathbb{R}$ there exist infinitely many $n$ with $\mu_n > M$.
    Then the peak-index set
    $$ \mathcal{P} \coloneq
       \Bigl\{ m \in \mathbb{N} \,:\, \mu_{m+1} > (1 + \delta_m)\, \max_{1 \le n \le m} \mu_n \Bigr\} $$
    is infinite. -/)
  (proof := /-- This is a trick attributed by Erd\H{o}s to Borel.
    Suppose for contradiction that $\mathcal{P}$ is finite, and let $n_0$ be its
    largest element (or $n_0 \coloneq 0$ if $\mathcal{P} = \emptyset$). Then for every
    integer $n \ge n_0 + 1$, the index $n$ is not in $\mathcal{P}$, hence
    $\mu_{n+1} \le (1 + \delta_n)\, \max_{k \le n} \mu_k$. An easy induction
    on $n \ge n_0 + 1$ gives
    $$ \mu_{n+1} \;\le\; \mu_{n_0+1} \prod_{k=n_0+1}^{n} (1 + \delta_k) \;\le\;
       \mu_{n_0+1} \prod_{k=1}^{\infty} (1 + \delta_k). $$
    Since $\prod_{k=1}^{\infty} (1 + \delta_k) \le \exp\!\bigl(\sum_{k=1}^{\infty} \delta_k\bigr)
    < \infty$, we conclude that $\{\mu_n\}_{n=1}^{\infty}$ is bounded above,
    contradicting $\limsup \mu_n = \infty$. -/)
  (title := /-- Infinitude of the Borel peak-index set. -/)
  (latexEnv := "lemma")]
lemma borel_peaks
    (δ μ : ℕ → ℝ)
    (hδ_pos : ∀ n : ℕ, 1 ≤ n → 0 < δ n)
    (hμ_pos : ∀ n : ℕ, 1 ≤ n → 0 < μ n)
    (hδ_summable : Summable (fun n : ℕ => if 1 ≤ n then δ n else 0))
    (hμ_limsup : ∀ M : ℝ, ∃ᶠ n in Filter.atTop, M < μ n) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ m → (1 + δ m) * μ n < μ (m + 1) := by sorry

@[blueprint "lem:integral-weighted-pattern-poly"
  (statement := /-- Fix real numbers $\eta, \tau$ with $0 \le \eta < \tau$.
    There exists a constant $C = C(\eta, \tau) > 0$ with the following property.
    For every monotonically non-decreasing sequence $e \le x_1 \le x_2 \le \dots$
    of real numbers, every non-negative sequence $\{y_k\}_{k=1}^{\infty}$
    satisfying $y_k \le k^\eta$ for all $k \ge 1$, and all integers
    $1 \le Q < R$ such that $x_k \ge k^{1+\tau}$ for every $k \in [Q, R]$,
    $$ \sum_{k=Q}^{R} \frac{y_k}{x_k} \;\le\; \frac{C}{x_Q^{(\tau - \eta)/(1 + \tau)}}. $$ -/)
  (proof := /-- This is the polynomial-growth case of Erd\H{o}s's dyadic block
    decomposition. For each integer $j \ge 0$ set
    $I(j) \coloneq \{ k \in [Q, R] : 2^j x_Q \le x_k \le 2^{j+1} x_Q \}$; because
    $\{x_k\}$ is non-decreasing, the sets $I(j)$ are disjoint intervals whose union
    is $[Q, R]$. Hence
    $$ \sum_{k=Q}^{R} \frac{y_k}{x_k}
       \;\le\; \sum_{j=0}^{\infty} \frac{\sum_{k \in I(j)} y_k}{2^j x_Q}. $$
    For $k \in I(j)$ one has $k^{1+\tau} \le x_k \le 2^{j+1} x_Q$, so
    $k \le (2^{j+1} x_Q)^{1/(1+\tau)}$. In particular $\#I(j) \le (2^{j+1} x_Q)^{1/(1+\tau)}$,
    and since $y_k \le k^\eta \le (2^{j+1} x_Q)^{\eta/(1+\tau)}$,
    $$ \sum_{k \in I(j)} y_k \;\le\; (2^{j+1} x_Q)^{(1+\eta)/(1+\tau)}. $$
    Substituting,
    $$ \sum_{k=Q}^{R} \frac{y_k}{x_k}
       \;\le\; \sum_{j=0}^{\infty} \frac{(2^{j+1} x_Q)^{(1+\eta)/(1+\tau)}}{2^j x_Q}
       \;\ll\; \frac{1}{x_Q^{(\tau - \eta)/(1 + \tau)}} \sum_{j=0}^{\infty} 2^{-j(\tau-\eta)/(1+\tau)}. $$
    Since $\tau > \eta$, the geometric series converges to a constant depending only on
    $\eta$ and $\tau$, giving the claim. -/)
  (title := /-- Dyadic tail estimate, polynomial growth case. -/)
  (latexEnv := "lemma")]
lemma integral_weighted_pattern_poly
    (η τ : ℝ) (hη : 0 ≤ η) (hτ : η < τ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x y : ℕ → ℝ)
        (hx_e : ∀ k, 1 ≤ k → Real.exp 1 ≤ x k)
        (hx_mono : ∀ m n, 1 ≤ m → m ≤ n → x m ≤ x n)
        (hy_nonneg : ∀ k, 1 ≤ k → 0 ≤ y k)
        (hy_bound : ∀ k, 1 ≤ k → y k ≤ (k : ℝ) ^ η)
        (Q R : ℕ) (hQ : 1 ≤ Q) (hQR : Q < R)
        (hx_poly : ∀ k, Q ≤ k → k ≤ R → (k : ℝ) ^ (1 + τ) ≤ x k),
          ∑ k ∈ Finset.Icc Q R, y k / x k ≤
            C / x Q ^ ((τ - η) / (1 + τ)) := by sorry

@[blueprint "lem:integral-weighted-pattern-exp"
  (statement := /-- Fix a real number $\eta \ge 0$. There exists a constant
    $C = C(\eta) > 0$ with the following property. For every monotonically
    non-decreasing sequence $e \le x_1 \le x_2 \le \dots$ of real numbers, every
    non-negative sequence $\{y_k\}_{k=1}^{\infty}$ satisfying $y_k \le k^\eta$ for
    all $k \ge 1$, and all integers $1 \le Q < R$ such that $x_k \ge e^{\,k}$ for
    every $k \in [Q, R]$,
    $$ \sum_{k=Q}^{R} \frac{y_k}{x_k} \;\le\; C\, \frac{(\log x_Q)^{1+\eta}}{x_Q}. $$ -/)
  (proof := /-- We reuse the dyadic block decomposition from
    \cref{lem:integral-weighted-pattern-poly}: for $j \ge 0$ set
    $I(j) \coloneq \{ k \in [Q, R] : 2^j x_Q \le x_k \le 2^{j+1} x_Q \}$.
    If $k \in I(j)$ then $e^k \le x_k \le 2^{j+1} x_Q$, so
    $k \le \log(2^{j+1} x_Q) = (j+1)\log 2 + \log x_Q \ll j + \log x_Q$,
    with an absolute implicit constant. Since $y_k \le k^\eta$,
    $\sum_{k \in I(j)} y_k \ll (j + \log x_Q)^{1+\eta}$. Combining,
    $$ \sum_{k=Q}^{R} \frac{y_k}{x_k}
       \;\le\; \sum_{j=0}^{\infty} \frac{\sum_{k \in I(j)} y_k}{2^j x_Q}
       \;\ll\; \frac{1}{x_Q} \sum_{j=0}^{\infty} \frac{(j + \log x_Q)^{1+\eta}}{2^j}. $$
    For any $L \ge 1$, $\sum_{j=0}^{\infty} (j + L)^{1+\eta}/2^j \ll L^{1+\eta}$ with
    implicit constant depending only on $\eta$. Taking $L = \log x_Q \ge 1$
    (which holds because $x_Q \ge e$) gives the claimed bound. -/)
  (title := /-- Dyadic tail estimate, exponential growth case. -/)
  (latexEnv := "lemma")]
lemma integral_weighted_pattern_exp
    (η : ℝ) (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x y : ℕ → ℝ)
        (hx_e : ∀ k, 1 ≤ k → Real.exp 1 ≤ x k)
        (hx_mono : ∀ m n, 1 ≤ m → m ≤ n → x m ≤ x n)
        (hy_nonneg : ∀ k, 1 ≤ k → 0 ≤ y k)
        (hy_bound : ∀ k, 1 ≤ k → y k ≤ (k : ℝ) ^ η)
        (Q R : ℕ) (hQ : 1 ≤ Q) (hQR : Q < R)
        (hx_exp : ∀ k, Q ≤ k → k ≤ R → Real.exp k ≤ x k),
          ∑ k ∈ Finset.Icc Q R, y k / x k ≤
            C * (Real.log (x Q)) ^ (1 + η) / x Q := by sorry

@[blueprint "lem:local-peak"
  (statement := /-- Fix a positive integer $d$, a function $w : \mathbb{N} \to \mathbb{N}$
    with $w_{d-1} \ge 1$, set $W \coloneq \max_{0 \le j \le d-1} w_j$, and let $c > 1$
    be a real number satisfying $P_{\mathbf{w}}(c) = 0$, where $P_{\mathbf{w}}$ is the
    polynomial in \cref{def:poly-w}. Equivalently, $(c - 1)\sum_{j=0}^{d-1} w_j c^j = W c^{d-1}$.
    Let $\{a_n\}_{n=1}^{\infty}$ be a sequence of positive integers, set
    $\mu_n \coloneq \log a_n / c^{\,n}$, and set $\delta_n \coloneq 1/n^2$.
    Let $P, Q \in \mathbb{N}$ with $P \ge 1$ and $Q \ge P + d - 2$. Suppose
    $$ (1 + \delta_Q)\, \mu_k \;<\; \mu_{Q+1}
       \qquad\text{for every } k \in [P, Q]. $$
    Then
    $$ \frac{(a_P\, a_{P+1} \cdots a_Q)^W}
            {a_{Q+2-d}^{w_0}\, a_{Q+3-d}^{w_1} \cdots a_{Q+1}^{w_{d-1}}}
       \;\le\; \left(\frac{1}{a_{Q+1}}\right)^{\!1/(Q^2 + 1)}. $$ -/)
  (proof := /-- Set $Q_0 \coloneq Q - d + 2 \ge P$ (using $Q \ge P + d - 2$).
    The hypothesis $P_{\mathbf{w}}(c) = 0$ rewrites as
    $W c^{d-1} = (c - 1) \sum_{j=0}^{d-1} w_j c^j$. Multiplying both sides by
    $c^{\,Q_0}/(c - 1)$ and summing $W\sum_{k=1}^{Q} c^{\,k} \le W c^{Q+1}/(c-1)$
    (geometric bound), we obtain
    $$ W\sum_{k=P}^{Q} c^{\,k} \;\le\; c^{\,Q_0} \sum_{j=0}^{d-1} w_j\, c^{\,j}. $$
    Taking logarithms of the desired left-hand side and using
    $\log a_k = c^{\,k} \mu_k$,
    $$ \log\!\frac{(a_P \cdots a_Q)^W}{a_{Q_0}^{w_0}\cdots a_{Q+1}^{w_{d-1}}}
       \;=\; W\sum_{k=P}^{Q} c^{\,k} \mu_k
        - \sum_{k=Q_0}^{Q+1} w_{k-Q_0}\, c^{\,k} \mu_k. $$
    Splitting the first sum at $Q_0$ and combining,
    $$ = \sum_{k=P}^{Q_0-1} W c^{\,k} \mu_k + \sum_{k=Q_0}^{Q} (W - w_{k-Q_0}) c^{\,k}\mu_k
          - w_{d-1}\, c^{\,Q+1} \mu_{Q+1}. $$
    Each coefficient $W - w_{k-Q_0}$ is non-negative. Using the peak hypothesis
    $\mu_k < \mu_{Q+1}/(1 + \delta_Q)$ for $k \in [P, Q]$, we bound the first two
    sums by $\mu_{Q+1}/(1 + \delta_Q)$ times their coefficient sum, which equals
    $W\sum_{k=P}^{Q} c^{\,k} - c^{\,Q_0}\sum_{j=0}^{d-2} w_j c^{\,j}$ and is
    at most $w_{d-1} c^{\,Q+1}$ by the geometric identity above. Therefore
    $$ \log\!\frac{(a_P \cdots a_Q)^W}{a_{Q_0}^{w_0}\cdots a_{Q+1}^{w_{d-1}}}
       \;\le\; \frac{-\delta_Q}{1 + \delta_Q}\, w_{d-1}\, c^{\,Q+1}\mu_{Q+1}
       \;\le\; -\frac{c^{\,Q+1}\mu_{Q+1}}{Q^2 + 1}, $$
    where the last step uses $w_{d-1} \ge 1$ and
    $\delta_Q/(1 + \delta_Q) \ge 1/(Q^2 + 1)$. Exponentiating and
    recalling $c^{\,Q+1}\mu_{Q+1} = \log a_{Q+1}$ yields the claimed bound. -/)
  (title := /-- Local-peak ratio inequality. -/)
  (latexEnv := "lemma")]
lemma local_peak
    (d : ℕ) (hd : 0 < d) (w : ℕ → ℕ) (hw_pos : 1 ≤ w (d - 1))
    (a : ℕ → ℕ) (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (c : ℝ) (hc_gt_one : 1 < c) (hc_root : poly_w d w c = 0)
    (P Q : ℕ) (hP_pos : 1 ≤ P) (hPQ : P + d ≤ Q + 2) (hQ_pos : 1 ≤ Q)
    (h_peak : ∀ k, P ≤ k → k ≤ Q →
      (1 + 1 / ((Q : ℝ) ^ 2)) * (Real.log (a k : ℝ) / c ^ k) <
        Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) :
    (∏ k ∈ Finset.Icc P Q, (a k : ℝ)) ^ ((Finset.range d).sup w : ℕ) /
        (∏ j ∈ Finset.range d, (a (Q + 2 - d + j) : ℝ) ^ w j) ≤
      (a (Q + 1) : ℝ) ^ (-(1 / ((Q : ℝ) ^ 2 + 1))) := by sorry

@[blueprint "lem:prop-case-A"
  (statement := /-- Assume the hypotheses of Theorem~\ref{thm:erdos1051-gen}
    (see \cref{thm:erdos1051-gen}). Adopt the shorthand
    $x_n \coloneq a_{n-d+1}^{w_0} a_{n-d+2}^{w_1} \cdots a_n^{w_{d-1}}$ for $n \ge d$,
    $y_n \coloneq b_{n-d+1}$, $D_N \coloneq \prod_{k=1}^{N} a_k^W$, and
    $r_N \coloneq \sum_{n=N+1}^{\infty} y_n/x_n$, with $W = \max_j w_j$,
    $M \coloneq \lceil 2(1+\tau)/(\tau-\eta)\rceil$.
    If there exist infinitely many indices $N$ with $x_{N+1} \ge D_N^{\,M}$,
    then $\liminf_{N \to \infty} D_N r_N = 0$. -/)
  (proof := /-- By \cref{lem:integral-weighted-pattern-poly} applied with
    $(x_k, y_k) = (x_{k+d-1}, y_{k+d-1})$ suitably shifted and letting the
    right endpoint $R \to \infty$, for every $N \ge d$ large enough,
    $$ r_N \;\ll\; \frac{1}{x_{N+1}^{\,\alpha}},
       \qquad \alpha \coloneq \frac{\tau - \eta}{1 + \tau} > 0. $$
    Consequently for any $N$ with $x_{N+1} \ge D_N^{\,M}$,
    $$ D_N r_N \;\ll\; \frac{D_N}{x_{N+1}^{\,\alpha}}
       \;\le\; \frac{x_{N+1}^{\,1/M}}{x_{N+1}^{\,\alpha}}
       \;=\; x_{N+1}^{\,1/M - \alpha}. $$
    By the choice $M = \lceil 2/\alpha \rceil$, we have $1/M \le \alpha/2$, hence
    $1/M - \alpha \le -\alpha/2 < 0$. The hypothesis
    $x_n \ge n^{1+\tau} \to \infty$ forces $x_{N+1} \to \infty$ along the given
    infinite set of indices, so $D_N r_N \to 0$ along that subsequence and therefore
    $\liminf D_N r_N = 0$. -/)
  (title := /-- Case (A): $x_{N+1}$ dominates $D_N^M$ infinitely often. -/)
  (latexEnv := "lemma")]
lemma prop_case_A
    (d : ℕ) (hd : 0 < d) (w : ℕ → ℕ) (hw_pos : 1 ≤ w (d - 1))
    (a : ℕ → ℕ) (b : ℕ → ℕ)
    (ha_pos : ∀ n : ℕ, 1 ≤ n → 0 < a n) (hb_pos : ∀ n : ℕ, 1 ≤ n → 0 < b n)
    (ha_mono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → a m ≤ a n)
    (η τ : ℝ) (heta : 0 < η) (htau_gt : η < τ)
    (hb_bound : ∀ n : ℕ, 1 ≤ n → (b n : ℝ) ≤ (n : ℝ) ^ η)
    (ha_prod_bound : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + τ) ≤ ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)
    (c : ℝ) (hc_gt_one : 1 < c) (hc_root : poly_w d w c = 0)
    (ha_limsup : ∀ M : ℝ, ∃ᶠ n in (Filter.atTop : Filter ℕ),
        M < (a n : ℝ) ^ ((1 : ℝ) / c ^ n))
    (M : ℕ) (hM : M = ⌈(2 : ℝ) * (1 + τ) / (τ - η)⌉.toNat)
    (h_caseA : ∃ᶠ N in Filter.atTop,
        (∏ k ∈ Finset.Icc 1 N, (a k : ℝ)) ^ (((Finset.range d).sup w : ℕ) * M) ≤
          ∏ j ∈ Finset.range d, (a (N + 1 + j) : ℝ) ^ w j) :
    Filter.liminf
        (fun N : ℕ =>
          (∏ k ∈ Finset.Icc 1 N, (a k : ℝ)) ^ ((Finset.range d).sup w : ℕ) *
            ∑' n : ℕ, (b (N + 1 + n) : ℝ) /
              ∏ j ∈ Finset.range d, (a (N + 1 + n + j) : ℝ) ^ w j)
        Filter.atTop ≤ 0 := by
  sorry_using [integral_weighted_pattern_poly]

@[blueprint "lem:prop-case-B"
  (statement := /-- Assume the hypotheses of Theorem~\ref{thm:erdos1051-gen}
    (see \cref{thm:erdos1051-gen}), and further assume that $a_n \ge e^n$ for every
    $n \in \mathbb{N}$. With the notation $\mu_n = \log a_n / c^{\,n}$,
    $\delta_n = 1/n^2$, $D_N = \prod_{k=1}^{N} a_k^W$, and
    $r_N = \sum_{n > N} b_n/(a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}})$,
    we have $\liminf_{N \to \infty} D_N r_N = 0$. -/)
  (proof := /-- Recall the peak-index set
    $\mathcal{P} = \{m \,:\, \mu_{m+1} > (1+\delta_m)\max_{n \le m} \mu_n\}$.
    By the hypothesis $\limsup_{n\to\infty} a_n^{1/c^{\,n}} = \infty$, we have
    $\limsup \mu_n = \infty$; also $\sum \delta_n < \infty$ since $\delta_n = 1/n^2$.
    Hence $\mathcal{P}$ is infinite by \cref{lem:borel-peaks}, and moreover
    $\mu_{N+1} \to \infty$ as $N \to \infty$ along $\mathcal{P}$.
    Take $N \in \mathcal{P}$ large. Because $a_n \ge e^n$ for every $n$,
    $x_n \ge a_n^{w_{d-1}} \ge a_n \ge e^n$ for every $n \ge d$.
    \cref{lem:integral-weighted-pattern-exp} applied with $Q = N + 1$ and $R \to \infty$
    gives
    $$ r_N \;\ll\; \frac{(\log x_{N+1})^{1+\eta}}{x_{N+1}}. $$
    \cref{lem:local-peak} with $P = 1$ and $Q = N$ (whose peak hypothesis is
    exactly $N \in \mathcal{P}$) yields
    $$ \frac{D_N}{x_{N+1}}
       = \frac{(a_1 \cdots a_N)^W}{x_{N+1}}
       \le a_{N+1}^{-1/(N^2+1)}. $$
    Combining the two bounds,
    $$ \log(D_N r_N)
       \;\le\; -\frac{\log a_{N+1}}{N^2 + 1} + (1+\eta)\log\log x_{N+1} + O(1). $$
    Since $x_{N+1} \le a_{N+1}^{\sum_j w_j}$, we have
    $\log\log x_{N+1} \le \log\log a_{N+1} + O(1) \ll N + \log \mu_{N+1}$, so
    $$ \log(D_N r_N) \;\le\; -\frac{c^{\,N+1} \mu_{N+1}}{N^2 + 1}
       + O(N) + O(\log \mu_{N+1}). $$
    As $N \to \infty$ along $\mathcal{P}$, the dominant term
    $-c^{\,N+1} \mu_{N+1}/(N^2+1) \to -\infty$ (using $c > 1$ and $\mu_{N+1} \to \infty$),
    whence $D_N r_N \to 0$ along $\mathcal{P}$ and therefore $\liminf D_N r_N = 0$. -/)
  (title := /-- Case (B): $a_n$ grows at least exponentially from the start. -/)
  (latexEnv := "lemma")]
lemma prop_case_B
    (d : ℕ) (hd : 0 < d) (w : ℕ → ℕ) (hw_pos : 1 ≤ w (d - 1))
    (a : ℕ → ℕ) (b : ℕ → ℕ)
    (ha_pos : ∀ n : ℕ, 1 ≤ n → 0 < a n) (hb_pos : ∀ n : ℕ, 1 ≤ n → 0 < b n)
    (ha_mono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → a m ≤ a n)
    (η τ : ℝ) (heta : 0 < η) (htau_gt : η < τ)
    (hb_bound : ∀ n : ℕ, 1 ≤ n → (b n : ℝ) ≤ (n : ℝ) ^ η)
    (ha_prod_bound : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + τ) ≤ ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)
    (c : ℝ) (hc_gt_one : 1 < c) (hc_root : poly_w d w c = 0)
    (ha_limsup : ∀ M : ℝ, ∃ᶠ n in (Filter.atTop : Filter ℕ),
        M < (a n : ℝ) ^ ((1 : ℝ) / c ^ n))
    (h_caseB : ∀ n : ℕ, 1 ≤ n → Real.exp (n : ℝ) ≤ (a n : ℝ)) :
    Filter.liminf
        (fun N : ℕ =>
          (∏ k ∈ Finset.Icc 1 N, (a k : ℝ)) ^ ((Finset.range d).sup w : ℕ) *
            ∑' n : ℕ, (b (N + 1 + n) : ℝ) /
              ∏ j ∈ Finset.range d, (a (N + 1 + n + j) : ℝ) ^ w j)
        Filter.atTop ≤ 0 := by
  sorry_using [borel_peaks, integral_weighted_pattern_exp, local_peak]

@[blueprint "lem:prop-case-C"
  (statement := /-- Assume the hypotheses of Theorem~\ref{thm:erdos1051-gen}
    (see \cref{thm:erdos1051-gen}). Further assume that (A) of
    \cref{lem:prop-case-A} fails, that is, $x_{n+1} < D_n^{\,M}$ for all
    sufficiently large $n$, and that (B) of \cref{lem:prop-case-B} fails, that is,
    there exist infinitely many $n$ with $a_n < e^n$.
    Then $\liminf_{N \to \infty} D_N r_N = 0$. -/)
  (proof := /-- Fix
    $\alpha \coloneq (\tau - \eta)/(1 + \tau)$,
    $M \coloneq \lceil 2/\alpha \rceil$, and
    $A \coloneq \max\{MW + 1, \prod_{n \ge 1} (1 + 1/n^2), W\sup_{x \ge 1} x^2/c^{\,x}\}$.
    Because (A) fails, $x_{n+1} < D_n^{\,M}$ for sufficiently large $n$, giving
    $D_{n+1} = a_{n+1}^W D_n \le (D_n^{\,M})^W D_n = D_n^{\,MW+1} \le D_n^{\,A}$. By
    iteration, $D_{n+k} \le D_n^{\,A^{\,k}}$ for large $n$ and all $k \ge 1$.
    Choose $R \in \mathcal{P}$ large (with $c^{\,R+1} > R+1$ and $\mu_{R+1} > 1$), so
    $a_{R+1} > e^{R+1}$. Let $P = P(R) < R$ be the largest index with
    $a_P < e^P$; by (B) this is well defined for large $R$, and $a_n \ge e^n$
    for every $n \in [P+1, R+1]$. Also $P(R) \to \infty$ as $R \to \infty$
    along $\mathcal{P}$, and $D_P \le a_P^{PW} \le e^{P^2 W}$. Combining
    with the iterated bound, $\mu_{P+k} \le A^{k+1}$ for $k \ge 1$ and every
    large $P$, so in particular $\mu_{R+1} \le A^{R-P+2}$, and
    $\mu_{R+1} \to \infty$ forces $R - P \to \infty$. Consider the local-peak set
    $$ \mathcal{P}^\ast = \{ m \in [P+d, R] \,:\, \mu_{m+1} > 1
       \text{ and } \mu_{m+1} > (1+\delta_m)\max_{P \le k \le m} \mu_k \}, $$
    nonempty because $R \in \mathcal{P}^\ast$. Let $Q = Q(R)$ be its smallest element.
    A straightforward induction using the minimality of $Q$ yields the bounds
    $\max_{P \le k \le Q} \mu_k \le A^{d+2}$, $\mu_{Q+1} > (1 + \delta_Q)\max_{P \le k \le Q}\mu_k$,
    $\mu_{Q+1} > 1$, and $Q(R) \to \infty$. We split
    $D_Q r_Q = \Sigma_1(R) + \Sigma_2(R)$ with
    $\Sigma_1(R) = D_Q \sum_{k=Q+1}^{R} y_k/x_k$ and
    $\Sigma_2(R) = D_Q \sum_{k > R} y_k/x_k$. For $\Sigma_1(R)$, apply
    \cref{lem:integral-weighted-pattern-exp} and \cref{lem:local-peak}
    (with peak index $Q$ relative to $P$): the result,
    after bounding $\log\log x_{Q+1} = O(Q)$, is
    $\log \Sigma_1(R) \le -c^{\,Q+1}/(Q^2+1) + O(Q^2) \to -\infty$ along
    $\mathcal{P} \ni R$. For $\Sigma_2(R)$, apply
    \cref{lem:integral-weighted-pattern-poly} with $Q = R+1$: the result is
    $\log \Sigma_2(R) \le c^{\,R+1}(-\alpha\mu_{R+1} + O(1)) \to -\infty$ along
    $\mathcal{P} \ni R$. Hence $D_{Q(R)} r_{Q(R)} \to 0$ and therefore
    $\liminf D_N r_N = 0$. -/)
  (title := /-- Case (C): neither the dominance nor the uniform exponential bound holds. -/)
  (latexEnv := "lemma")]
lemma prop_case_C
    (d : ℕ) (hd : 0 < d) (w : ℕ → ℕ) (hw_pos : 1 ≤ w (d - 1))
    (a : ℕ → ℕ) (b : ℕ → ℕ)
    (ha_pos : ∀ n : ℕ, 1 ≤ n → 0 < a n) (hb_pos : ∀ n : ℕ, 1 ≤ n → 0 < b n)
    (ha_mono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → a m ≤ a n)
    (η τ : ℝ) (heta : 0 < η) (htau_gt : η < τ)
    (hb_bound : ∀ n : ℕ, 1 ≤ n → (b n : ℝ) ≤ (n : ℝ) ^ η)
    (ha_prod_bound : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + τ) ≤ ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)
    (c : ℝ) (hc_gt_one : 1 < c) (hc_root : poly_w d w c = 0)
    (ha_limsup : ∀ M : ℝ, ∃ᶠ n in (Filter.atTop : Filter ℕ),
        M < (a n : ℝ) ^ ((1 : ℝ) / c ^ n))
    (M : ℕ) (hM : M = ⌈(2 : ℝ) * (1 + τ) / (τ - η)⌉.toNat)
    (h_notA : ∀ᶠ n in Filter.atTop,
        ∏ j ∈ Finset.range d, (a (n + 1 + j) : ℝ) ^ w j <
          (∏ k ∈ Finset.Icc 1 n, (a k : ℝ)) ^ (((Finset.range d).sup w : ℕ) * M))
    (h_notB : ∃ᶠ n in (Filter.atTop : Filter ℕ), (a n : ℝ) < Real.exp (n : ℝ)) :
    Filter.liminf
        (fun N : ℕ =>
          (∏ k ∈ Finset.Icc 1 N, (a k : ℝ)) ^ ((Finset.range d).sup w : ℕ) *
            ∑' n : ℕ, (b (N + 1 + n) : ℝ) /
              ∏ j ∈ Finset.range d, (a (N + 1 + n + j) : ℝ) ^ w j)
        Filter.atTop ≤ 0 := by
  sorry_using [borel_peaks, integral_weighted_pattern_poly, integral_weighted_pattern_exp, local_peak]

@[blueprint "lem:prop-erdos1051"
  (statement := /-- Assume the hypotheses of Theorem~\ref{thm:erdos1051-gen}
    (see \cref{thm:erdos1051-gen}), and let $D_N \coloneq \prod_{k=1}^{N} a_k^{W}$
    and $r_N \coloneq \sum_{n=N+1}^{\infty} b_n/(a_n^{w_0} \cdots a_{n+d-1}^{w_{d-1}})$
    with $W = \max_j w_j$. Then
    $$ \liminf_{N \to \infty} D_N\, r_N \;=\; 0. $$ -/)
  (proof := /-- We argue by a trichotomy. With
    $\alpha = (\tau-\eta)/(1+\tau)$ and $M = \lceil 2/\alpha \rceil$, exactly one
    of the following holds: (A) there are infinitely many $N$ with
    $x_{N+1} \ge D_N^{\,M}$; (B) $a_n \ge e^n$ for every $n \in \mathbb{N}$;
    or (C) neither (A) nor (B) holds. In case (A), \cref{lem:prop-case-A}
    gives $\liminf D_N r_N \le 0$; since the quantity is non-negative,
    $\liminf D_N r_N = 0$. In case (B), \cref{lem:prop-case-B} does the same.
    In case (C), \cref{lem:prop-case-C} does the same. -/)
  (title := /-- Proposition: liminf of $D_N r_N$ vanishes. -/)
  (latexEnv := "lemma")]
lemma prop_erdos1051
    (d : ℕ) (hd : 0 < d) (w : ℕ → ℕ) (hw_pos : 1 ≤ w (d - 1))
    (a : ℕ → ℕ) (b : ℕ → ℕ)
    (ha_pos : ∀ n : ℕ, 1 ≤ n → 0 < a n) (hb_pos : ∀ n : ℕ, 1 ≤ n → 0 < b n)
    (ha_mono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → a m ≤ a n)
    (η τ : ℝ) (heta : 0 < η) (htau_gt : η < τ)
    (hb_bound : ∀ n : ℕ, 1 ≤ n → (b n : ℝ) ≤ (n : ℝ) ^ η)
    (ha_prod_bound : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + τ) ≤ ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)
    (c : ℝ) (hc_gt_one : 1 < c) (hc_root : poly_w d w c = 0)
    (ha_limsup : ∀ M : ℝ, ∃ᶠ n in (Filter.atTop : Filter ℕ),
        M < (a n : ℝ) ^ ((1 : ℝ) / c ^ n)) :
    Filter.liminf
        (fun N : ℕ =>
          (∏ k ∈ Finset.Icc 1 N, (a k : ℝ)) ^ ((Finset.range d).sup w : ℕ) *
            ∑' n : ℕ, (b (N + 1 + n) : ℝ) /
              ∏ j ∈ Finset.range d, (a (N + 1 + n + j) : ℝ) ^ w j)
        Filter.atTop ≤ 0 := by
  sorry_using [prop_case_A, prop_case_B, prop_case_C]

@[blueprint "thm:erdos1051-gen"
  (statement := /-- Fix a positive integer $d$ and a tuple of non-negative
    integers $\mathbf{w} = (w_0, w_1, \dots, w_{d-1})$ with $w_{d-1} \ge 1$; set
    $W \coloneq \max\{w_0, \dots, w_{d-1}\}$. Let $c > 1$ be a real number
    satisfying $P_{\mathbf{w}}(c) = 0$, where $P_{\mathbf{w}}$ is the polynomial
    defined in \cref{def:poly-w}. Let $\{a_n\}_{n=1}^{\infty}$ be a
    monotonically non-decreasing sequence of positive integers and
    $\{b_n\}_{n=1}^{\infty}$ a sequence of positive integers. Assume that there
    exist real numbers $0 < \eta < \tau$ such that for every $n \in \mathbb{N}$,
    $$ b_n \le n^\eta \qquad\text{and}\qquad
       a_n^{w_0} a_{n+1}^{w_1} \cdots a_{n+d-1}^{w_{d-1}} \ge n^{1+\tau}, $$
    and that
    $$ \limsup_{n \to \infty} a_n^{1/c^{\,n}} = \infty. $$
    Then the series
    $$ S_{\mathbf{w}}\bigl(\{a_n\}, \{b_n\}\bigr)
       \coloneq \sum_{n=1}^{\infty}
         \frac{b_n}{a_n^{w_0} a_{n+1}^{w_1} \cdots a_{n+d-1}^{w_{d-1}}} $$
    is irrational. -/)
  (proof := /-- Set $D_N \coloneq \prod_{k=1}^{N} a_k^W$ and
    $r_N \coloneq \sum_{n > N} b_n/(a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}})$, so that
    $S = \sum_{n=1}^{\infty} z_n$ with $z_n = b_n/(a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}}) \in \mathbb{Q}_{\ge 0}$.
    Each of $a_d^{w_0} a_{d+1}^{w_1} \cdots$ for $1 \le n \le N$ divides $D_N$
    (because $w_j \le W$ for every $j$), so $D_N \sum_{n=1}^{N} z_n \in \mathbb{Z}$.
    The hypothesis $\limsup a_n^{1/c^{\,n}} = \infty$ combined with the growth
    assumption guarantees that $z_n > 0$ for every $n$ (the numerator is at
    least $1$ and the denominator is finite). By \cref{lem:prop-erdos1051},
    $\liminf_{N \to \infty} D_N r_N = 0 \le 0$, and \cref{lem:mahler-criterion} concludes
    that $S$ is irrational. -/)
  (title := /-- Irrationality of $\sum b_n/(a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}})$. -/)
  (latexEnv := "theorem")]
theorem erdos1051_gen
    (d : ℕ) (hd : 0 < d) (w : ℕ → ℕ) (hw_pos : 1 ≤ w (d - 1))
    (a : ℕ → ℕ) (b : ℕ → ℕ)
    (ha_pos : ∀ n : ℕ, 1 ≤ n → 0 < a n) (hb_pos : ∀ n : ℕ, 1 ≤ n → 0 < b n)
    (ha_mono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → a m ≤ a n)
    (η τ : ℝ) (heta : 0 < η) (htau_gt : η < τ)
    (hb_bound : ∀ n : ℕ, 1 ≤ n → (b n : ℝ) ≤ (n : ℝ) ^ η)
    (ha_prod_bound : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + τ) ≤ ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)
    (c : ℝ) (hc_gt_one : 1 < c) (hc_root : poly_w d w c = 0)
    (ha_limsup : ∀ M : ℝ, ∃ᶠ n in (Filter.atTop : Filter ℕ),
        M < (a n : ℝ) ^ ((1 : ℝ) / c ^ n)) :
    Irrational
      (∑' n : ℕ, (b (n + 1) : ℝ) /
        ∏ j ∈ Finset.range d, (a (n + 1 + j) : ℝ) ^ w j) := by
  sorry_using [mahler_criterion, prop_erdos1051]

@[blueprint "lem:negative"
  (statement := /-- Fix a positive integer $d$ and a tuple of non-negative
    integers $\mathbf{w} = (w_0, \dots, w_{d-1})$ with $w_{d-1} \ge 1$. Let
    $\{\beta_n\}_{n=1}^{\infty}$ and $\{\gamma_n\}_{n=1}^{\infty}$ be monotonically
    non-decreasing sequences of positive integers with $\beta_n \le \gamma_n$ for
    every $n \ge 1$, and assume
    $$ \sum_{n=1}^{\infty} \frac{1}{\beta_n^{w_0}\beta_{n+1}^{w_1}\cdots\beta_{n+d-1}^{w_{d-1}}}
       \;<\; \infty, $$
    $$ \lim_{n \to \infty} \frac{\beta_n}{\gamma_n} = 0, $$
    and
    $$ \lim_{n \to \infty}
       \Bigl(\frac{\beta_n}{\gamma_{n+1}}\Bigr)^{w_0}\cdots
       \Bigl(\frac{\beta_{n+d-2}}{\gamma_{n+d-1}}\Bigr)^{w_{d-2}}
       \Bigl(\frac{\beta_{n+d-1}}{\beta_{n+d}}\Bigr)^{w_{d-1}}\beta_{n+d-1}
       \;=\; \infty. $$
    Then the set of series
    $$ \Bigl\{ \sum_{n=1}^{\infty}
       \frac{1}{a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}}}
       \;:\; a_n \in [\beta_n, \gamma_n] \cap \mathbb{N}, \; \forall n \in \mathbb{N} \Bigr\} $$
    is a finite union of non-degenerate closed bounded intervals, and in
    particular contains a rational number. -/)
  (proof := /-- Write $J_n \coloneq [\beta_n, \gamma_n]\cap \mathbb{N}$ and for a
    choice $(a_1, \dots, a_N)$ with $a_n \in J_n$ write
    $S(a_1, \dots, a_N, \cdot_{N+1}, \cdot_{N+2}, \dots)$ for the partial series
    with prescribed head and tail. It suffices to show that for all sufficiently
    large $N$ and every tuple $(a_1, \dots, a_N) \in \prod_{n \le N} J_n$, the
    closed interval
    $$ \bigl[\,S(a_1,\dots,a_N,\gamma_{N+1},\gamma_{N+2},\dots),
              S(a_1,\dots,a_N,\beta_{N+1},\beta_{N+2},\dots)\,\bigr] $$
    equals the union over $a_{N+1} \in J_{N+1}$ of
    $[\,S(a_1,\dots,a_N,a_{N+1},\gamma_{N+2},\dots),
       S(a_1,\dots,a_N,a_{N+1},\beta_{N+2},\dots)\,]$.
    Once this is established, the set of sums equals the finite union over
    $(a_1, \dots, a_M) \in \prod_{n \le M} J_n$ of the closed intervals
    $[\,S(a_1,\dots,a_M,\gamma,\gamma,\dots),\, S(a_1,\dots,a_M,\beta,\beta,\dots)\,]$;
    any rational in such an interval can be realized by a further inductive
    choice of $a_{M+1}, a_{M+2}, \dots$ with $a_n \in J_n$, because the nested
    intervals have lengths shrinking to zero by the summability hypothesis.
    \\
    The key inequality to verify is that for large $N$, every tuple
    $(a_1, \dots, a_{N+1})$ with $a_{N+1} < \gamma_{N+1}$ satisfies
    $$ S(a_1,\dots,a_{N+1},\gamma_{N+2},\dots)
       \;\le\; S(a_1,\dots,a_N,a_{N+1}+1,\beta_{N+2},\dots). $$
    Using termwise inequalities $1/\gamma_n^{w_0}\cdots \gamma_{n+d-1}^{w_{d-1}}
    \le 1/\beta_n^{w_0}\cdots \beta_{n+d-1}^{w_{d-1}}$ and similar bounds on
    intermediate terms, the inequality reduces to a comparison between the two
    ``edge'' terms at indices $n = N - d + 2$ and $n = N - d + 3$. After algebraic
    rearrangement this becomes
    $$ \Bigl(\frac{a_{N-d+2}}{a_{N-d+3}}\Bigr)^{\!w_0}\cdots
       \Bigl(\frac{a_N}{a_{N+1}}\Bigr)^{\!w_{d-2}}
       \Bigl(\frac{a_{N+1}}{\beta_{N+2}}\Bigr)^{\!w_{d-1}} a_{N+1}
       \;\ge\; \frac{a_{N+1}\bigl(1 - (a_{N+1}/(a_{N+1}+1))^{w_{d-1}}\bigr)}
                    {(a_{N+1}/(a_{N+1}+1))^{w_{d-2}} - (\beta_{N+2}/\gamma_{N+2})^{w_{d-1}}}. $$
    Using $\lim_{x \to \infty} x(1 - (x/(x+1))^{w_{d-1}}) = w_{d-1}$ and
    $\lim_n \beta_n/\gamma_n = 0$, the right-hand side is bounded. The left-hand
    side is bounded below by
    $(\beta_{N-d+2}/\gamma_{N-d+3})^{w_0}\cdots (\beta_{N+1}/\beta_{N+2})^{w_{d-1}} \beta_{N+1}$,
    which tends to $\infty$ by the third hypothesis; hence the inequality holds
    for all large $N$. -/)
  (title := /-- Non-constructive realization of rational sums on a product of intervals. -/)
  (latexEnv := "lemma")]
lemma negative
    (d : ℕ) (hd : 0 < d) (w : ℕ → ℕ) (hw_pos : 1 ≤ w (d - 1))
    (β γ : ℕ → ℕ)
    (hβ_pos : ∀ n, 1 ≤ n → 0 < β n) (hγ_pos : ∀ n, 1 ≤ n → 0 < γ n)
    (hβ_mono : ∀ m n, 1 ≤ m → m ≤ n → β m ≤ β n)
    (hγ_mono : ∀ m n, 1 ≤ m → m ≤ n → γ m ≤ γ n)
    (hβ_le_γ : ∀ n, 1 ≤ n → β n ≤ γ n)
    (h_summable : Summable (fun n : ℕ => if 1 ≤ n then
        (1 : ℝ) / ∏ j ∈ Finset.range d, (β (n + j) : ℝ) ^ w j else 0))
    (h_ratio_zero : Filter.Tendsto (fun n : ℕ => (β n : ℝ) / (γ n : ℝ))
        Filter.atTop (𝓝 0))
    (h_cond : Filter.Tendsto
        (fun n : ℕ =>
          (∏ j ∈ Finset.range (d - 1),
            ((β (n + j) : ℝ) / (γ (n + 1 + j) : ℝ)) ^ w j) *
          ((β (n + d - 1) : ℝ) / (β (n + d) : ℝ)) ^ w (d - 1) *
          (β (n + d - 1) : ℝ))
        Filter.atTop Filter.atTop) :
    ∃ a : ℕ → ℕ,
      (∀ n, 1 ≤ n → β n ≤ a n ∧ a n ≤ γ n) ∧
      ∃ q : ℚ, (q : ℝ) =
        ∑' n : ℕ,
          (1 : ℝ) / ∏ j ∈ Finset.range d, (a (n + 1 + j) : ℝ) ^ w j := by sorry

@[blueprint "thm:erdos1051-sharp-T2"
  (statement := /-- Fix a positive integer $d$ and let $\psi > 1$ be a real number
    satisfying $\psi^d = \psi^{d-1} + 1$. For every $C \in (1, \infty)$ there
    exists a strictly increasing sequence of positive integers
    $\{a_n\}_{n=1}^{\infty}$ such that
    $$ \lim_{n \to \infty} a_n^{1/\psi^{\,n}} = C
       \qquad\text{and}\qquad
       \sum_{n=1}^{\infty}
       \frac{1}{a_n\, a_{n+1}\, \cdots\, a_{n+d-1}} \in \mathbb{Q}. $$ -/)
  (proof := /-- We specialize \cref{lem:negative} to the weight tuple
    $\mathbf{w} = (1, 1, \dots, 1)$, so that $w_{d-1} = 1$ and the polynomial
    $\widetilde{P}_{\mathbf{w}}(x) = (x-1)(1+x+\cdots+x^{d-1}) - x^{d-1}
    = x^d - x^{d-1} - 1$ has $\psi$ as its unique positive root (with $\psi > 1$).
    Given $C > 1$, define for $n \ge 1$
    $$ \beta_n \coloneq \bigl\lfloor C^{\,\psi^{\,n} + n^2 + 1} \bigr\rfloor,
       \qquad
       \gamma_n \coloneq \bigl\lfloor C^{\,\psi^{\,n} + n^2 + n} \bigr\rfloor. $$
    Both sequences are non-decreasing integers with $\beta_n \le \gamma_n$ and
    $\beta_n \to \infty$. The summability hypothesis of \cref{lem:negative}
    follows from $\beta_n \ge C^{\psi^{\,n}/2}$ for large $n$, a doubly exponential
    growth. The limit $\beta_n/\gamma_n = C^{n^2 + 1 - n^2 - n} = C^{1-n} \to 0$.
    The third condition expands using $\psi^d = \psi^{d-1} + 1$ to
    $\lim_{n\to\infty} C^{\sum_j (\psi^{\,n+j} - \psi^{\,n+j+1}) + \psi^{\,n+d-1} + n^2 + O(n)}
    = \lim_{n\to\infty} C^{n^2 + O(n)} = \infty$, because the $\psi^{\,\cdot}$-terms
    telescope to $-\psi^{\,n+d-1}$ via
    $\sum_{j=0}^{d-1}(\psi^{n+j} - \psi^{n+j+1}) = -\psi^{\,n+d-1}$ (using
    $\psi^d - \psi^{d-1} = 1$ throughout is not quite needed here; the cancellation is a
    direct telescoping identity combined with the root equation).
    \cref{lem:negative} produces an integer sequence $\{a_n\}$ with $\beta_n \le a_n \le \gamma_n$
    and $\sum_{n \ge 1} 1/(a_n a_{n+1} \cdots a_{n+d-1}) \in \mathbb{Q}$. The growth
    $\lim a_n^{1/\psi^{\,n}} = C$ follows from $\beta_n, \gamma_n \sim C^{\psi^{\,n}}$
    on a logarithmic scale. The sequence need not be strictly increasing initially, but
    strict monotonicity is guaranteed from some index onward (once $\gamma_n < \beta_{n+1}$),
    and modifying finitely many early terms to be strictly increasing does not affect
    the rationality of the sum or the asymptotic growth. -/)
  (title := /-- Existence of rational-sum sequences with prescribed growth rate (Sharp, Part 2). -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_T2
    (d : ℕ) (hd : 0 < d) (ψ : ℝ) (hψ : 1 < ψ)
    (hψ_eq : ψ ^ d = ψ ^ (d - 1) + 1)
    (C : ℝ) (hC : 1 < C) :
    ∃ a : ℕ → ℕ,
      (∀ n, 1 ≤ n → 0 < a n) ∧
      (∀ m n, 1 ≤ m → m < n → a m < a n) ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / ψ ^ n))
        Filter.atTop (𝓝 C) ∧
      (∃ q : ℚ, (q : ℝ) =
        ∑' n : ℕ,
          (1 : ℝ) / ∏ j ∈ Finset.range d, (a (n + 1 + j) : ℝ)) := by
  sorry_using [negative]

@[blueprint "thm:erdos1051-sharp-T1"
  (statement := /-- Fix a positive integer $d$ and let $\psi > 1$ be a real number
    satisfying $\psi^d = \psi^{d-1} + 1$. For every monotonically non-decreasing
    sequence of positive integers $\{a_n\}_{n=1}^{\infty}$ satisfying
    $$ \lim_{n \to \infty} a_n^{1/\psi^{\,n}} = \infty, $$
    the series
    $$ \sum_{n=1}^{\infty}
       \frac{1}{a_n\, a_{n+1}\, \cdots\, a_{n+d-1}} $$
    is irrational. -/)
  (proof := /-- We specialize \cref{thm:erdos1051-gen} to the weight tuple
    $\mathbf{w} = (1, 1, \dots, 1)$, so that $W = 1$ and the weighted polynomial
    $P_{\mathbf{w}}(x) = (x-1)(1 + x + \cdots + x^{d-1}) - x^{d-1} = x^d - x^{d-1} - 1$
    has $\psi$ as a positive root greater than $1$; hence we may take
    $c_{\mathbf{w}} = \psi$ in \cref{thm:erdos1051-gen}. Taking $b_n \coloneq 1$ and
    any $\eta \in (0, 1)$, the hypothesis $b_n \le n^\eta$ holds trivially for
    large $n$ (and the irrationality is unaffected by modifying finitely many
    leading terms). Because $\lim a_n^{1/\psi^{\,n}} = \infty$, we have
    $a_n \ge n^{2}$ for every sufficiently large $n$, whence
    $a_n\, a_{n+1} \cdots a_{n+d-1} \ge n^{2} \ge n^{1 + \tau}$ for any $\tau \in (\eta, 1)$
    and large $n$. Finally, $\lim a_n^{1/\psi^{\,n}} = \infty$ entails in particular
    $\limsup a_n^{1/\psi^{\,n}} = \infty$. Invoking \cref{thm:erdos1051-gen}
    yields the irrationality of the series. -/)
  (title := /-- Irrationality of $\sum 1/(a_n \cdots a_{n+d-1})$ under $\lim a_n^{1/\psi^n} = \infty$ (Sharp, Part 1). -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_T1
    (d : ℕ) (hd : 0 < d) (ψ : ℝ) (hψ : 1 < ψ)
    (hψ_eq : ψ ^ d = ψ ^ (d - 1) + 1)
    (a : ℕ → ℕ)
    (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (ha_mono : ∀ m n, 1 ≤ m → m ≤ n → a m ≤ a n)
    (ha_lim : Filter.Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / ψ ^ n))
        Filter.atTop Filter.atTop) :
    Irrational
      (∑' n : ℕ, (1 : ℝ) /
        ∏ j ∈ Finset.range d, (a (n + 1 + j) : ℝ)) := by
  sorry_using [erdos1051_gen]

@[blueprint "thm:question-positive-answer"
  (statement := /-- Let $\{a_n\}_{n=1}^{\infty}$ be a strictly increasing sequence
    of positive integers satisfying
    $$ \liminf_{n \to \infty} a_n^{1/2^{\,n}} > 1. $$
    Then the series
    $$ \sum_{n=1}^{\infty} \frac{1}{a_n\, a_{n+1}} $$
    is irrational. -/)
  (proof := /-- This is a positive answer to the question posed by Erd\H{o}s and
    Graham. Let $\phi = (1 + \sqrt{5})/2$ denote the golden ratio, so that
    $\phi > 1$ and $\phi^2 = \phi + 1$, i.e., $\phi$ is the unique value of
    $\psi > 1$ satisfying $\psi^2 = \psi^{2-1} + 1$ in the case $d = 2$.
    Since $\phi < 2$, the hypothesis $\liminf_{n \to \infty} a_n^{1/2^{\,n}} > 1$
    combined with \cref{lem:hypothesis-strengthening} (applied with
    $\vartheta = 2$ and $\theta = \phi$) gives $\lim_{n \to \infty} a_n^{1/\phi^{\,n}} = \infty$.
    A strictly increasing integer sequence is in particular non-decreasing, so
    \cref{thm:erdos1051-sharp-T1} (with $d = 2$ and $\psi = \phi$) applies and
    yields the irrationality of $\sum_{n=1}^{\infty} 1/(a_n a_{n+1})$. -/)
  (title := /-- Positive answer to the Erd\H{o}s--Graham Question (problem 1051). -/)
  (latexEnv := "theorem")]
theorem question_positive_answer
    (a : ℕ → ℕ)
    (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (ha_strict : ∀ m n, 1 ≤ m → m < n → a m < a n)
    (h_liminf : ∃ κ : ℝ, 1 < κ ∧ ∀ᶠ n in Filter.atTop,
        κ ≤ (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) :
    Irrational
      (∑' n : ℕ, (1 : ℝ) / ((a (n + 1) : ℝ) * (a (n + 2) : ℝ))) := by
  sorry_using [hypothesis_strengthening, erdos1051_sharp_T1]
