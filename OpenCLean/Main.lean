import Mathlib
import Architect

set_option linter.all false
set_option maxHeartbeats 0

open scoped BigOperators

@[blueprint "def:positive-int-seq"
  (statement := /-- A sequence $a : \mathbb{N} \to \mathbb{N}$ is a sequence of positive
    integers if every term is strictly positive.  Throughout the blueprint the index $n=0$
    represents the first term of the sequence in the paper. -/)
  (title := /-- Positive integer sequences -/)
  (latexEnv := "definition")]
def positive_int_seq (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < a n

@[blueprint "def:growth-gauge"
  (statement := /-- For a positive integer sequence $a$ and a real base $c$, define the
    growth gauge
    \[
      G_{a,c}(n)=a_n^{1/c^n}.
    \]
    This is the expression appearing in all limsup, liminf, and limit hypotheses. -/)
  (title := /-- Double-exponential growth gauge -/)
  (latexEnv := "definition")]
noncomputable def growth_gauge (a : ℕ → ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  (a n : ℝ) ^ ((1 : ℝ) / c ^ n)

@[blueprint "def:liminf-two-growth-gt-one"
  (statement := /-- The condition $\liminf_{n\to\infty} a_n^{1/2^n}>1$ is represented by
    the existence of a number $\rho>1$ such that $\rho\le a_n^{1/2^n}$ for all sufficiently
    large $n$. -/)
  (title := /-- Liminf growth above one at base two -/)
  (latexEnv := "definition")]
def liminf_two_growth_gt_one (a : ℕ → ℕ) : Prop :=
  ∃ ρ : ℝ, 1 < ρ ∧
    Filter.Eventually (fun n : ℕ => ρ ≤ growth_gauge a (2 : ℝ) n) Filter.atTop

@[blueprint "def:unbounded-growth"
  (statement := /-- A real sequence $u_n$ is unbounded along arbitrarily late indices if,
    for every real threshold $B$ and every starting index $N$, some $n\ge N$ satisfies
    $B\le u_n$.  This is the concrete form of the assertion that the limsup is infinite. -/)
  (title := /-- Unboundedness along the cofinal tail -/)
  (latexEnv := "definition")]
def unbounded_growth (u : ℕ → ℝ) : Prop :=
  ∀ B : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ B ≤ u n

@[blueprint "def:window-product"
  (statement := /-- For a sequence $a$ and a length $d$, define
    \[
      A_{n,d}=a_n a_{n+1}\cdots a_{n+d-1}.
    \]
    The empty product convention is inherited from `Finset.prod`, although all target
    theorems assume $d>0$. -/)
  (title := /-- Consecutive unweighted product -/)
  (latexEnv := "definition")]
noncomputable def window_product (a : ℕ → ℕ) (d n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range d, (a (n + j) : ℝ)

@[blueprint "def:weighted-window-product"
  (statement := /-- For weights $w_0,\ldots,w_{d-1}$, define the weighted consecutive
    denominator
    \[
      X_n=a_n^{w_0}a_{n+1}^{w_1}\cdots a_{n+d-1}^{w_{d-1}}.
    \] -/)
  (title := /-- Weighted consecutive product -/)
  (latexEnv := "definition")]
noncomputable def weighted_window_product (a : ℕ → ℕ) (w : ℕ → ℕ) (d n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ (w j)

@[blueprint "def:window-series"
  (statement := /-- The unweighted consecutive-product series is
    \[
      \sum_{n=0}^{\infty} \frac{1}{a_n a_{n+1}\cdots a_{n+d-1}}.
    \] -/)
  (title := /-- Unweighted consecutive-product series -/)
  (latexEnv := "definition")]
noncomputable def window_series (a : ℕ → ℕ) (d : ℕ) : ℝ :=
  ∑' n : ℕ, (1 : ℝ) / window_product a d n

@[blueprint "def:weighted-series"
  (statement := /-- The weighted series associated to $a$, $b$, $w$, and $d$ is
    \[
      \sum_{n=0}^{\infty}
      \frac{b_n}{a_n^{w_0}a_{n+1}^{w_1}\cdots a_{n+d-1}^{w_{d-1}}}.
    \] -/)
  (title := /-- Weighted reciprocal series -/)
  (latexEnv := "definition")]
noncomputable def weighted_series (a b : ℕ → ℕ) (w : ℕ → ℕ) (d : ℕ) : ℝ :=
  ∑' n : ℕ, (b n : ℝ) / weighted_window_product a w d n

@[blueprint "def:partial-sum-through"
  (statement := /-- The partial sum through index $N$ of a real sequence $z$ is
    $\sum_{n=0}^{N} z_n$. -/)
  (title := /-- Partial sums through an index -/)
  (latexEnv := "definition")]
noncomputable def partial_sum_through (z : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), z n

@[blueprint "def:normalizing-product"
  (statement := /-- The normalizing denominator used in the Mahler criterion is
    \[
      D_N=\prod_{k=0}^{N} a_k^W.
    \] -/)
  (title := /-- Normalizing product -/)
  (latexEnv := "definition")]
noncomputable def normalizing_product (a : ℕ → ℕ) (W N : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (N + 1), (a k : ℝ) ^ W

@[blueprint "def:weighted-series-tail"
  (statement := /-- The tail after the index $N$ of the weighted series is
    \[
      r_N=\sum_{k=N+1}^{\infty}
      \frac{b_k}{a_k^{w_0}\cdots a_{k+d-1}^{w_{d-1}}}.
    \] -/)
  (title := /-- Weighted series tails -/)
  (latexEnv := "definition")]
noncomputable def weighted_series_tail (a b : ℕ → ℕ) (w : ℕ → ℕ) (d N : ℕ) : ℝ :=
  ∑' k : ℕ, (b (N + 1 + k) : ℝ) /
    weighted_window_product a w d (N + 1 + k)

@[blueprint "def:normalised-tails-arbitrarily-small"
  (statement := /-- The normalized tails are arbitrarily small along a cofinal sequence of
    indices if for every $\varepsilon>0$ and every starting index $N_0$, some $N\ge N_0$
    satisfies $D_N r_N<\varepsilon$. -/)
  (title := /-- Vanishing normalized tails along a subsequence -/)
  (latexEnv := "definition")]
noncomputable def normalised_tails_arbitrarily_small
    (a b : ℕ → ℕ) (w : ℕ → ℕ) (d W : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧
    normalizing_product a W N * weighted_series_tail a b w d N < ε

@[blueprint "def:is-window-max"
  (statement := /-- The integer $W$ is the maximum of $w_0,\ldots,w_{d-1}$ if every
    weight in the window is at most $W$ and some weight in the window is equal to $W$. -/)
  (title := /-- Maximum weight predicate -/)
  (latexEnv := "definition")]
def is_window_max (w : ℕ → ℕ) (d W : ℕ) : Prop :=
  (∀ j : ℕ, j < d → w j ≤ W) ∧ ∃ j : ℕ, j < d ∧ w j = W

@[blueprint "def:weighted-root-polynomial"
  (statement := /-- The polynomial expression in the positive theorem is
    \[
      P_{\mathbf w}(x)=(x-1)\sum_{j=0}^{d-1} w_j x^j-Wx^{d-1}.
    \] -/)
  (title := /-- Positive-theorem root polynomial -/)
  (latexEnv := "definition")]
noncomputable def weighted_root_polynomial (w : ℕ → ℕ) (d W : ℕ) (x : ℝ) : ℝ :=
  (x - 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * x ^ j) - (W : ℝ) * x ^ (d - 1)

@[blueprint "def:construction-root-polynomial"
  (statement := /-- The polynomial expression in the construction theorem is
    \[
      \widetilde P_{\mathbf w}(x)=(x-1)\sum_{j=0}^{d-1} w_j x^j-x^{d-1}.
    \] -/)
  (title := /-- Construction root polynomial -/)
  (latexEnv := "definition")]
noncomputable def construction_root_polynomial (w : ℕ → ℕ) (d : ℕ) (x : ℝ) : ℝ :=
  (x - 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * x ^ j) - x ^ (d - 1)

@[blueprint "def:is-unique-positive-root"
  (statement := /-- A real number $c$ is the unique positive root of a real-valued expression
    $F$ if $c>0$, $F(c)=0$, and every positive root of $F$ is equal to $c$. -/)
  (title := /-- Unique positive root predicate -/)
  (latexEnv := "definition")]
def is_unique_positive_root (F : ℝ → ℝ) (c : ℝ) : Prop :=
  0 < c ∧ F c = 0 ∧ ∀ x : ℝ, 0 < x → F x = 0 → x = c

@[blueprint "def:sharp-root-condition"
  (statement := /-- The sharp unweighted root condition says that $\psi>1$, that
    $\psi^d=\psi^{d-1}+1$, and that $\psi$ is the unique positive solution of this
    equation. -/)
  (title := /-- Sharp unweighted root condition -/)
  (latexEnv := "definition")]
def sharp_root_condition (d : ℕ) (ψ : ℝ) : Prop :=
  1 < ψ ∧ ψ ^ d = ψ ^ (d - 1) + 1 ∧
    ∀ x : ℝ, 0 < x → x ^ d = x ^ (d - 1) + 1 → x = ψ

@[blueprint "def:peak-index"
  (statement := /-- Given positive sequences $\delta$ and $\mu$, an index $m$ is a peak
    index if $\mu_{m+1}$ is larger than $(1+\delta_m)\mu_n$ for every $n\le m$. -/)
  (title := /-- Local peak indices -/)
  (latexEnv := "definition")]
def peak_index (δ μ : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ n : ℕ, n ≤ m → μ (m + 1) > (1 + δ m) * μ n

@[blueprint "def:weighted-general-hypotheses"
  (statement := /-- The hypotheses of the weighted irrationality theorem consist of a positive
    window length, positive integer sequences $a$ and $b$, monotonicity of $a$, a last positive
    weight, the maximum-weight predicate for $W$, the positive root condition for $c$, the
    limsup growth condition for $a$, and the existence of exponents $0<\eta<\tau$ giving
    $b_n\le (n+1)^\eta$ and
    $a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}}\ge (n+1)^{1+\tau}$ for every $n$. -/)
  (title := /-- Weighted theorem hypotheses -/)
  (latexEnv := "definition")]
noncomputable def weighted_general_hypotheses
    (d : ℕ) (w : ℕ → ℕ) (W : ℕ) (c : ℝ) (a b : ℕ → ℕ) : Prop :=
  0 < d ∧ positive_int_seq a ∧ positive_int_seq b ∧ Monotone a ∧
    1 ≤ w (d - 1) ∧ is_window_max w d W ∧
    is_unique_positive_root (weighted_root_polynomial w d W) c ∧
    unbounded_growth (fun n : ℕ => growth_gauge a c n) ∧
    ∃ η τ : ℝ, 0 < η ∧ η < τ ∧
      (∀ n : ℕ, (b n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ η) ∧
      (∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (1 + τ) ≤ weighted_window_product a w d n)

@[blueprint "def:sequence-in-band"
  (statement := /-- A sequence $a$ lies in the interval band $[\beta_n,\gamma_n]$ if
    $\beta_n\le a_n\le\gamma_n$ for every $n$. -/)
  (title := /-- Sequence constrained to an interval band -/)
  (latexEnv := "definition")]
def sequence_in_band (β γ a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, β n ≤ a n ∧ a n ≤ γ n

@[blueprint "def:negative-interval-hypotheses"
  (statement := /-- The hypotheses for the interval-family construction are the positivity and
    monotonicity of the endpoint sequences $\beta$ and $\gamma$, the inclusion
    $\beta_n\le\gamma_n$, convergence of the lower-endpoint reciprocal series,
    $\beta_n/\gamma_n\to0$, and the growth condition corresponding to equation (4.3) in
    the paper. -/)
  (title := /-- Interval-family construction hypotheses -/)
  (latexEnv := "definition")]
noncomputable def negative_interval_hypotheses
    (d : ℕ) (w β γ : ℕ → ℕ) : Prop :=
  0 < d ∧ positive_int_seq β ∧ positive_int_seq γ ∧ Monotone β ∧ Monotone γ ∧
    (∀ n : ℕ, β n ≤ γ n) ∧
    Summable (fun n : ℕ => (1 : ℝ) / weighted_window_product β w d n) ∧
    Filter.Tendsto (fun n : ℕ => (β n : ℝ) / (γ n : ℝ)) Filter.atTop (nhds (0 : ℝ)) ∧
    Filter.Tendsto
      (fun n : ℕ =>
        (∏ j ∈ Finset.range (d - 1),
          ((β (n + j) : ℝ) / (γ (n + j + 1) : ℝ)) ^ (w j)) *
        (((β (n + d - 1) : ℝ) / (β (n + d) : ℝ)) ^ (w (d - 1))) *
        (β (n + d - 1) : ℝ))
      Filter.atTop Filter.atTop

@[blueprint "lem:mahler-irrationality-criterion"
  (statement := /-- Let $z_n$ be a non-negative real series with infinitely many positive
    terms, sum $S$, and positive integer normalizers $D_N$ such that
    $D_N\sum_{n=0}^{N}z_n$ is an integer for every $N$.  If $S$ is rational, then the
    normalized tails are eventually bounded below by a positive constant. -/)
  (proof := /-- Write $S=p/q$ with $p,q\in\mathbb Z$ and $q>0$.  For each $N$, the number
    $D_N(S-\sum_{n=0}^{N}z_n)$ is a positive rational whose denominator divides $q$; hence it
    is at least $1/q$.  Positivity follows because the tail contains a positive term after
    every index. -/)
  (title := /-- Mahler irrationality criterion -/)
  (latexEnv := "lemma")]
lemma mahler_irrationality_criterion
    (z : ℕ → ℝ) (D : ℕ → ℕ) (S : ℝ)
    (hz_nonneg : ∀ n : ℕ, 0 ≤ z n)
    (hz_positive_frequently : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < z n)
    (hD_pos : ∀ N : ℕ, 0 < D N)
    (hS : HasSum z S)
    (hpartial_int : ∀ N : ℕ, ∃ m : ℤ,
      (D N : ℝ) * partial_sum_through z N = (m : ℝ))
    (hS_rat : ∃ q : ℚ, S = (q : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ Filter.Eventually
      (fun N : ℕ => ε ≤ (D N : ℝ) * (S - partial_sum_through z N)) Filter.atTop := by
  sorry

@[blueprint "lem:borel-peak-indices-infinite"
  (statement := /-- If $\delta_n>0$, $\sum_n\delta_n<\infty$, $\mu_n>0$, and $\mu_n$ is
    unbounded along the cofinal tail, then there are arbitrarily large peak indices $m$ for
    which $\mu_{m+1}>(1+\delta_m)\mu_n$ for all $n\le m$. -/)
  (proof := /-- If only finitely many peak indices existed, then after the last one the
    recursive inequality $\mu_{n+1}\le (1+\delta_n)\max_{k\le n}\mu_k$ would hold.  Iterating
    this inequality and using the convergence of $\prod_n(1+\delta_n)$, which follows from
    $\sum_n\delta_n<\infty$, would bound the entire tail of $\mu$, contradicting
    unboundedness. -/)
  (title := /-- Borel--Erdos peak lemma -/)
  (latexEnv := "lemma")]
lemma borel_peak_indices_infinite
    (δ μ : ℕ → ℝ)
    (hδ_pos : ∀ n : ℕ, 0 < δ n)
    (hδ_summable : Summable δ)
    (hμ_pos : ∀ n : ℕ, 0 < μ n)
    (hμ_unbounded : unbounded_growth μ) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ peak_index δ μ m := by
  sorry

@[blueprint "lem:weighted-tail-polynomial-estimate"
  (statement := /-- Let $x_k$ be nondecreasing and positive, and let $0\le y_k\le(k+1)^\eta$.
    If $x_k\ge(k+1)^{1+\tau}$ on $Q\le k\le R$ with $\eta<\tau$, then the finite tail
    $\sum_{k=Q}^{R}y_k/x_k$ is bounded by a constant multiple of
    $x_Q^{-(\tau-\eta)/(1+\tau)}$. -/)
  (proof := /-- Partition the indices according to dyadic blocks
    $2^j x_Q\le x_k\le2^{j+1}x_Q$.  In each block the lower bound for $x_k$ bounds both
    the largest possible index and the size of $y_k$.  Summing the resulting geometric series
    gives the asserted estimate because $\tau>\eta$. -/)
  (title := /-- Polynomial dyadic tail estimate -/)
  (latexEnv := "lemma")]
lemma weighted_tail_polynomial_estimate
    (x y : ℕ → ℝ) (Q R : ℕ) (η τ : ℝ)
    (hx_mono : Monotone x)
    (hx_pos : ∀ k : ℕ, 0 < x k)
    (hy_nonneg : ∀ k : ℕ, 0 ≤ y k)
    (hy_growth : ∀ k : ℕ, y k ≤ ((k + 1 : ℕ) : ℝ) ^ η)
    (hpoly : ∀ k : ℕ, Q ≤ k → k ≤ R → ((k + 1 : ℕ) : ℝ) ^ (1 + τ) ≤ x k)
    (hη_nonneg : 0 ≤ η)
    (hητ : η < τ)
    (hQR : Q ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      (∑ k ∈ Finset.Icc Q R, y k / x k) ≤ C / (x Q) ^ ((τ - η) / (1 + τ)) := by
  sorry

@[blueprint "lem:weighted-tail-exponential-estimate"
  (statement := /-- Let $x_k$ be nondecreasing and positive, and let $0\le y_k\le(k+1)^\eta$.
    If $x_k\ge e^k$ on $Q\le k\le R$, then
    $\sum_{k=Q}^{R}y_k/x_k$ is bounded by a constant multiple of
    $(\log x_Q)^{1+\eta}/x_Q$. -/)
  (proof := /-- Use the same dyadic partition as in the polynomial estimate.  The lower bound
    $e^k\le x_k\le2^{j+1}x_Q$ gives $k\ll j+\log x_Q$, and therefore
    $y_k\ll(j+\log x_Q)^\eta$.  Summing the dyadic blocks yields the claimed logarithmic
    factor. -/)
  (title := /-- Exponential dyadic tail estimate -/)
  (latexEnv := "lemma")]
lemma weighted_tail_exponential_estimate
    (x y : ℕ → ℝ) (Q R : ℕ) (η : ℝ)
    (hx_mono : Monotone x)
    (hx_pos : ∀ k : ℕ, 0 < x k)
    (hy_nonneg : ∀ k : ℕ, 0 ≤ y k)
    (hy_growth : ∀ k : ℕ, y k ≤ ((k + 1 : ℕ) : ℝ) ^ η)
    (hexp : ∀ k : ℕ, Q ≤ k → k ≤ R → Real.exp (k : ℝ) ≤ x k)
    (hη_nonneg : 0 ≤ η)
    (hQR : Q ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      (∑ k ∈ Finset.Icc Q R, y k / x k) ≤ C * (Real.log (x Q)) ^ (1 + η) / x Q := by
  sorry

@[blueprint "lem:local-peak-product-bound"
  (statement := /-- Suppose $Q$ is a local peak for
    $\mu_n=(\log a_n)/c^n$ and $c$ is the positive root attached to the weights.  Then the
    product of the normalizing factors from $P$ to $Q$ is dominated by the next weighted
    denominator, with a saving of order $a_{Q+1}^{-1/(Q+1)^2+1}$. -/)
  (proof := /-- Taking logarithms reduces the claim to the inequality
    $W\sum_{k=P}^{Q}c^k\le c^{Q-d+2}\sum_{j=0}^{d-1}w_jc^j$, which is exactly the root
    equation defining $c$, together with the peak inequality for the values of $\mu_k$.  The
    last term $w_{d-1}c^{Q+1}\mu_{Q+1}$ supplies the negative saving, and exponentiating gives
    the displayed product estimate. -/)
  (title := /-- Local peak product estimate -/)
  (latexEnv := "lemma")]
lemma local_peak_product_bound
    (d W P Q : ℕ) (w a : ℕ → ℕ) (c : ℝ)
    (hd : 0 < d)
    (hroot : is_unique_positive_root (weighted_root_polynomial w d W) c)
    (hpos : positive_int_seq a)
    (hpeak : peak_index
      (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ)))
      (fun n : ℕ => Real.log (a n : ℝ) / c ^ n) Q)
    (hPQ : P + d ≤ Q + 2) :
    (∏ k ∈ Finset.Icc P Q, (a k : ℝ) ^ W) /
        weighted_window_product a w d (Q + 1 - d + 1) ≤
      ((1 : ℝ) / (a (Q + 1) : ℝ)) ^
        ((1 : ℝ) / ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)) := by
  sorry

@[blueprint "lem:tail-liminf-zero-case-large-next-denominator"
  (statement := /-- In Case A of the proposition, arbitrarily many indices satisfy
    $x_{N+1}\ge D_N^M$.  Along these indices the polynomial dyadic estimate forces
    $D_Nr_N$ to tend to zero. -/)
  (proof := /-- Apply \cref{lem:weighted-tail-polynomial-estimate} to the tail beginning at
    $N+1$.  The hypothesis $x_{N+1}\ge D_N^M$ converts the resulting bound for $r_N$ into
    $D_Nr_N\ll x_{N+1}^{1/M-\alpha}$, and $M$ is chosen so that $1/M<\alpha$. -/)
  (title := /-- Tail proposition, large next denominator case -/)
  (latexEnv := "lemma")]
lemma tail_liminf_zero_case_large_next_denominator
    (d W M : ℕ) (w a b : ℕ → ℕ) (c : ℝ)
    (hM : 0 < M)
    (h : weighted_general_hypotheses d w W c a b)
    (hlarge : ∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧
      (normalizing_product a W N) ^ M ≤ weighted_window_product a w d (N + 1)) :
    normalised_tails_arbitrarily_small a b w d W := by
  sorry_using [weighted_tail_polynomial_estimate]

@[blueprint "lem:tail-liminf-zero-case-eventually-exponential"
  (statement := /-- In Case B of the proposition, every $a_n$ is at least $e^n$.  At the peak
    indices supplied by Borel's lemma, the local-peak product estimate and the exponential
    dyadic estimate imply $D_Nr_N\to0$. -/)
  (proof := /-- The exponential lower bound permits the use of
    \cref{lem:weighted-tail-exponential-estimate} on each tail.  The peak indices are supplied
    by \cref{lem:borel-peak-indices-infinite}.  At those indices,
    \cref{lem:local-peak-product-bound} gives a negative exponential contribution
    $-c^{N+1}\mu_{N+1}/(N^2+1)$, which dominates the logarithmic factor in the tail estimate. -/)
  (title := /-- Tail proposition, exponential case -/)
  (latexEnv := "lemma")]
lemma tail_liminf_zero_case_eventually_exponential
    (d W : ℕ) (w a b : ℕ → ℕ) (c : ℝ)
    (h : weighted_general_hypotheses d w W c a b)
    (hexponential : ∀ n : ℕ, Real.exp (n : ℝ) ≤ (a n : ℝ)) :
    normalised_tails_arbitrarily_small a b w d W := by
  sorry_using [weighted_tail_exponential_estimate, borel_peak_indices_infinite,
    local_peak_product_bound]

@[blueprint "lem:tail-liminf-zero-case-mixed"
  (statement := /-- In Case C of the proposition, neither Case A nor Case B holds.  One works
    between the last subexponential index $P$ and a later Borel peak $R$, chooses the first
    local peak $Q$ in this interval, and splits $D_Qr_Q$ into the sum over $Q<k\le R$ and
    the remaining tail.  Both pieces tend to zero. -/)
  (proof := /-- The failure of Case A gives an iterative bound for the normalizers after the
    last subexponential index, while the failure of Case B supplies such indices arbitrarily
    far out.  The first local peak is obtained from \cref{lem:borel-peak-indices-infinite}.
    The sum from $Q+1$ to $R$ is estimated by \cref{lem:weighted-tail-exponential-estimate}
    and \cref{lem:local-peak-product-bound}; the tail after $R$ is estimated by
    \cref{lem:weighted-tail-polynomial-estimate}.  The source proof shows that both logarithms
    tend to $-\infty$. -/)
  (title := /-- Tail proposition, mixed case -/)
  (latexEnv := "lemma")]
lemma tail_liminf_zero_case_mixed
    (d W M : ℕ) (w a b : ℕ → ℕ) (c : ℝ)
    (hM : 0 < M)
    (h : weighted_general_hypotheses d w W c a b)
    (hsmall_next : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      weighted_window_product a w d (N + 1) < (normalizing_product a W N) ^ M)
    (hinfinitely_subexp : ∀ N0 : ℕ, ∃ n : ℕ, N0 ≤ n ∧
      (a n : ℝ) < Real.exp (n : ℝ)) :
    normalised_tails_arbitrarily_small a b w d W := by
  sorry_using [borel_peak_indices_infinite, weighted_tail_exponential_estimate,
    local_peak_product_bound, weighted_tail_polynomial_estimate]

@[blueprint "lem:weighted-tail-liminf-zero"
  (statement := /-- Under the hypotheses of the weighted theorem, the normalized tails
    $D_Nr_N$ have liminf zero; equivalently, they are arbitrarily small along a cofinal
    sequence of indices. -/)
  (proof := /-- Choose $M$ as in the source proof and split into the three exhaustive cases.
    Case A is \cref{lem:tail-liminf-zero-case-large-next-denominator}; Case B is
    \cref{lem:tail-liminf-zero-case-eventually-exponential}; and Case C is
    \cref{lem:tail-liminf-zero-case-mixed}. -/)
  (title := /-- Vanishing liminf of normalized tails -/)
  (latexEnv := "lemma")]
lemma weighted_tail_liminf_zero
    (d W : ℕ) (w a b : ℕ → ℕ) (c : ℝ)
    (h : weighted_general_hypotheses d w W c a b) :
    normalised_tails_arbitrarily_small a b w d W := by
  sorry_using [tail_liminf_zero_case_large_next_denominator,
    tail_liminf_zero_case_eventually_exponential, tail_liminf_zero_case_mixed]

@[blueprint "lem:weighted-series-has-sum"
  (statement := /-- Under the polynomial lower bound in the weighted hypotheses, the weighted
    reciprocal series has sum equal to its `tsum` value. -/)
  (proof := /-- The lower bound
    $a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}}\ge(n+1)^{1+\tau}$ and the upper bound
    $b_n\le(n+1)^\eta$ with $\eta<\tau$ dominate the series by a convergent $p$-series.
    Therefore the `tsum` defining the weighted series is its genuine sum. -/)
  (title := /-- Convergence of the weighted reciprocal series -/)
  (latexEnv := "lemma")]
lemma weighted_series_has_sum
    (d W : ℕ) (w a b : ℕ → ℕ) (c : ℝ)
    (h : weighted_general_hypotheses d w W c a b) :
    HasSum (fun n : ℕ => (b n : ℝ) / weighted_window_product a w d n)
      (weighted_series a b w d) := by
  sorry

@[blueprint "lem:weighted-denominators-clear"
  (statement := /-- The normalizer $D_N=\prod_{k=0}^{N}a_k^W$ clears the denominators of
    every weighted term with index at most $N$, so the normalized partial sum is an integer. -/)
  (proof := /-- Each denominator with index at most $N$ uses only powers of $a_0,\ldots,a_N$,
    and every weight is at most $W$.  Since $b_n$ is an integer, multiplying the partial sum by
    $D_N$ gives an integer. -/)
  (title := /-- Integer normalized partial sums -/)
  (latexEnv := "lemma")]
lemma weighted_denominators_clear
    (d W : ℕ) (w a b : ℕ → ℕ) (c : ℝ)
    (h : weighted_general_hypotheses d w W c a b) :
    ∀ N : ℕ, ∃ m : ℤ,
      normalizing_product a W N *
        partial_sum_through (fun n : ℕ => (b n : ℝ) / weighted_window_product a w d n) N =
          (m : ℝ) := by
  sorry

@[blueprint "thm:erdos1051-general"
  (statement := /-- Fix a positive integer $d$ and non-negative weights
    $w_0,\ldots,w_{d-1}$ with $w_{d-1}\ge1$.  Let $W$ be the maximum weight, and let $c$ be
    the unique positive root of
    \[
      (x-1)\sum_{j=0}^{d-1}w_jx^j-Wx^{d-1}.
    \]
    If $a_n$ is a nondecreasing sequence of positive integers, $b_n$ is a positive integer
    sequence, the stated polynomial upper and lower bounds hold for some $0<\eta<\tau$, and
    $a_n^{1/c^n}$ is unbounded along arbitrarily late indices, then the weighted reciprocal
    series is irrational. -/)
  (proof := /-- By \cref{lem:weighted-series-has-sum}, the weighted series has the sum given
    by its `tsum` value.  By \cref{lem:weighted-denominators-clear}, the normalizers $D_N$
    make the partial sums integral.  If the sum were rational, then
    \cref{lem:mahler-irrationality-criterion} would give a positive eventual lower bound for
    $D_Nr_N$.  This contradicts \cref{lem:weighted-tail-liminf-zero}, which gives a cofinal
    sequence along which $D_Nr_N$ is arbitrarily small. -/)
  (title := /-- Weighted Erdős--Graham irrationality theorem -/)
  (latexEnv := "theorem")]
theorem erdos1051_general
    (d W : ℕ) (w a b : ℕ → ℕ) (c : ℝ)
    (h : weighted_general_hypotheses d w W c a b) :
    Irrational (weighted_series a b w d) := by
  sorry_using [weighted_series_has_sum, weighted_denominators_clear,
    mahler_irrationality_criterion, weighted_tail_liminf_zero]

@[blueprint "lem:all-ones-weight-root-identification"
  (statement := /-- For the all-ones weight vector and $W=1$, the weighted root polynomial is
    $x^d-x^{d-1}-1$.  Hence the root condition in the weighted theorem is exactly the sharp
    equation $\psi^d=\psi^{d-1}+1$. -/)
  (proof := /-- The finite geometric identity
    $(x-1)\sum_{j=0}^{d-1}x^j=x^d-1$ converts the weighted polynomial with all weights equal
    to one into $x^d-x^{d-1}-1$.  The uniqueness clause is precisely the uniqueness clause in
    the sharp root condition. -/)
  (title := /-- All-ones positive root identification -/)
  (latexEnv := "lemma")]
lemma all_ones_weight_root_identification
    (d : ℕ) (ψ : ℝ)
    (hd : 0 < d)
    (hψ : sharp_root_condition d ψ) :
    is_unique_positive_root (weighted_root_polynomial (fun _ : ℕ => 1) d 1) ψ := by
  sorry

@[blueprint "lem:all-ones-weighted-series-eq-window-series"
  (statement := /-- If $b_n=1$ and all weights are equal to one, then the weighted series is
    exactly the unweighted consecutive-product series. -/)
  (proof := /-- Each factor in the weighted denominator is raised to the first power, and the
    numerator is identically one.  Thus the summand in the weighted series agrees term by term
    with the summand defining the unweighted window series. -/)
  (title := /-- All-ones weighted series is the window series -/)
  (latexEnv := "lemma")]
lemma all_ones_weighted_series_eq_window_series
    (a : ℕ → ℕ) (d : ℕ) :
    weighted_series a (fun _ : ℕ => 1) (fun _ : ℕ => 1) d = window_series a d := by
  sorry

@[blueprint "lem:sharp-hypotheses-fit-general-theorem"
  (statement := /-- The hypotheses of the sharp positive theorem imply the packaged hypotheses
    of the weighted theorem for the all-ones weights, $W=1$, and $b_n=1$. -/)
  (proof := /-- The root condition is \cref{lem:all-ones-weight-root-identification}.  The
    numerator bound is immediate from $b_n=1$.  The lower polynomial denominator bound follows
    after discarding a finite prefix from the assumption $a_n^{1/\psi^n}\to\infty$; changing
    finitely many initial inequalities does not affect the irrationality argument. -/)
  (title := /-- Sharp hypotheses specialize to weighted hypotheses -/)
  (latexEnv := "lemma")]
lemma sharp_hypotheses_fit_general_theorem
    (d : ℕ) (ψ : ℝ) (a : ℕ → ℕ)
    (hd : 0 < d)
    (hψ : sharp_root_condition d ψ)
    (ha_pos : positive_int_seq a)
    (ha_mono : Monotone a)
    (ha_growth : Filter.Tendsto (fun n : ℕ => growth_gauge a ψ n) Filter.atTop Filter.atTop) :
    weighted_general_hypotheses d (fun _ : ℕ => 1) 1 ψ a (fun _ : ℕ => 1) := by
  sorry_using [all_ones_weight_root_identification]

@[blueprint "lem:sharp-positive-from-general"
  (statement := /-- The sharp unweighted positive theorem follows from the weighted theorem by
    taking all weights and all numerators equal to one. -/)
  (proof := /-- The assumptions give the weighted hypotheses by
    \cref{lem:sharp-hypotheses-fit-general-theorem}.  Applying
    \cref{thm:erdos1051-general} yields irrationality of the all-ones weighted series, and
    \cref{lem:all-ones-weighted-series-eq-window-series} identifies that series with the
    unweighted window series. -/)
  (title := /-- Sharp positive theorem from the weighted theorem -/)
  (latexEnv := "lemma")]
lemma sharp_positive_from_general
    (d : ℕ) (ψ : ℝ) (a : ℕ → ℕ)
    (hd : 0 < d)
    (hψ : sharp_root_condition d ψ)
    (ha_pos : positive_int_seq a)
    (ha_mono : Monotone a)
    (ha_growth : Filter.Tendsto (fun n : ℕ => growth_gauge a ψ n) Filter.atTop Filter.atTop) :
    Irrational (window_series a d) := by
  sorry_using [sharp_hypotheses_fit_general_theorem, erdos1051_general,
    all_ones_weighted_series_eq_window_series]

@[blueprint "thm:erdos1051-sharp-positive"
  (statement := /-- Fix a positive integer $d$ and let $\psi>1$ be the unique positive
    solution of $\psi^d=\psi^{d-1}+1$.  If $a_n$ is a nondecreasing sequence of positive
    integers and $a_n^{1/\psi^n}\to\infty$, then
    \[
      \sum_{n=0}^{\infty}\frac{1}{a_n a_{n+1}\cdots a_{n+d-1}}
    \]
    is irrational. -/)
  (proof := /-- This is exactly \cref{lem:sharp-positive-from-general}. -/)
  (title := /-- Sharp positive unweighted theorem -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_positive
    (d : ℕ) (ψ : ℝ) (a : ℕ → ℕ)
    (hd : 0 < d)
    (hψ : sharp_root_condition d ψ)
    (ha_pos : positive_int_seq a)
    (ha_mono : Monotone a)
    (ha_growth : Filter.Tendsto (fun n : ℕ => growth_gauge a ψ n) Filter.atTop Filter.atTop) :
    Irrational (window_series a d) := by
  sorry_using [sharp_positive_from_general]

@[blueprint "lem:liminf-two-growth-gives-sharp-d-two-growth"
  (statement := /-- If $\liminf a_n^{1/2^n}>1$, then for the positive root $\psi$ of
    $x^2=x+1$ the sharper growth condition $a_n^{1/\psi^n}\to\infty$ holds. -/)
  (proof := /-- The root $\psi$ for $d=2$ is the golden ratio and satisfies $1<\psi<2$.
    If $a_n^{1/2^n}$ is eventually bounded below by a number greater than one, then replacing
    $2^n$ by the smaller denominator $\psi^n$ forces the corresponding powers to tend to
    infinity. -/)
  (title := /-- Base-two liminf implies golden-ratio divergence -/)
  (latexEnv := "lemma")]
lemma liminf_two_growth_gives_sharp_d_two_growth
    (a : ℕ → ℕ)
    (ha_pos : positive_int_seq a)
    (hliminf : liminf_two_growth_gt_one a) :
    ∃ ψ : ℝ, sharp_root_condition 2 ψ ∧
      Filter.Tendsto (fun n : ℕ => growth_gauge a ψ n) Filter.atTop Filter.atTop := by
  sorry

@[blueprint "lem:erdos1051-question-from-sharp"
  (statement := /-- The original Erdős--Graham assertion follows from the sharp positive
    theorem in the case $d=2$. -/)
  (proof := /-- By \cref{lem:liminf-two-growth-gives-sharp-d-two-growth}, the base-two
    liminf hypothesis gives a number $\psi$ satisfying the sharp root condition for $d=2$ and
    the divergence hypothesis required in \cref{thm:erdos1051-sharp-positive}.  Since a
    strictly increasing sequence is nondecreasing, the theorem applies to the two-term window
    series. -/)
  (title := /-- Original Erdős--Graham question from the sharp theorem -/)
  (latexEnv := "lemma")]
lemma erdos1051_question_from_sharp
    (a : ℕ → ℕ)
    (ha_pos : positive_int_seq a)
    (ha_strict : StrictMono a)
    (hliminf : liminf_two_growth_gt_one a) :
    Irrational (window_series a 2) := by
  sorry_using [liminf_two_growth_gives_sharp_d_two_growth, erdos1051_sharp_positive]

@[blueprint "thm:erdos1051-question"
  (statement := /-- If $a_0<a_1<a_2<\cdots$ is a sequence of positive integers and
    $\liminf_{n\to\infty}a_n^{1/2^n}>1$, then
    \[
      \sum_{n=0}^{\infty}\frac{1}{a_n a_{n+1}}
    \]
    is irrational. -/)
  (proof := /-- This is \cref{lem:erdos1051-question-from-sharp}. -/)
  (title := /-- Erdős--Graham two-term irrationality question -/)
  (latexEnv := "theorem")]
theorem erdos1051_question
    (a : ℕ → ℕ)
    (ha_pos : positive_int_seq a)
    (ha_strict : StrictMono a)
    (hliminf : liminf_two_growth_gt_one a) :
    Irrational (window_series a 2) := by
  sorry_using [erdos1051_question_from_sharp]

@[blueprint "lem:interval-family-contains-rational"
  (statement := /-- Under the interval-family hypotheses for endpoint sequences $\beta_n$ and
    $\gamma_n$, the set of weighted sums obtained by choosing each
    $a_n\in[\beta_n,\gamma_n]\cap\mathbb N$ is a finite union of nondegenerate compact
    intervals.  In particular, one such sum is rational. -/)
  (proof := /-- Write the possible tails after a finite prefix as closed intervals.  The gap
    condition ensures that, from some level onward, consecutive choices of $a_{N+1}$ produce
    overlapping intervals.  Therefore the full set of sums is the finite union of the intervals
    arising from finitely many initial choices, and hence contains a rational point. -/)
  (title := /-- Interval-family rational value lemma -/)
  (latexEnv := "lemma")]
lemma interval_family_contains_rational
    (d : ℕ) (w β γ : ℕ → ℕ)
    (h : negative_interval_hypotheses d w β γ) :
    ∃ a : ℕ → ℕ, sequence_in_band β γ a ∧
      ∃ q : ℚ, weighted_series a (fun _ : ℕ => 1) w d = (q : ℝ) := by
  sorry

@[blueprint "lem:constructed-bounds-satisfy-interval-hypotheses"
  (statement := /-- For the construction root $c$ and any $C>1$, the endpoint sequences
    $\beta_n=\lfloor C^{c^n+n^2+1}\rfloor$ and
    $\gamma_n=\lfloor C^{c^n+n^2+n}\rfloor$ satisfy the interval-family hypotheses and force
    every sequence in the band to have growth limit $C$. -/)
  (proof := /-- The convergence of the lower-endpoint reciprocal series and the limit
    $\beta_n/\gamma_n\to0$ are immediate from the definitions.  The gap condition is obtained
    by substituting the exponents and using the equation
    $(c-1)\sum_{j=0}^{d-1}w_jc^j=c^{d-1}$; the remaining exponent is $n^2+O(n)$, so the
    required expression tends to infinity. -/)
  (title := /-- Constructed endpoint bands satisfy the interval lemma -/)
  (latexEnv := "lemma")]
lemma constructed_bounds_satisfy_interval_hypotheses
    (d : ℕ) (w : ℕ → ℕ) (c C : ℝ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hc : is_unique_positive_root (construction_root_polynomial w d) c)
    (hC : 1 < C) :
    ∃ β γ : ℕ → ℕ, negative_interval_hypotheses d w β γ ∧
      ∀ a : ℕ → ℕ, sequence_in_band β γ a →
        Filter.Tendsto (fun n : ℕ => growth_gauge a c n) Filter.atTop (nhds C) := by
  sorry

@[blueprint "lem:finite-prefix-modification-preserves-rationality-and-growth"
  (statement := /-- If a positive integer sequence is eventually strictly increasing, has
    growth limit $C$, and gives a rational weighted sum, then modifying finitely many initial
    terms can make it strictly increasing while preserving both the growth limit and the
    rationality of the sum. -/)
  (proof := /-- The growth condition is unaffected by changing finitely many terms.  The
    change in the series is a finite rational sum because all changed terms are integers and
    only finitely many summands involve them.  Adding or subtracting a rational number preserves
    rationality.  The double-exponential room in the tail allows the finite prefix to be chosen
    strictly below the eventual tail. -/)
  (title := /-- Finite-prefix correction for the construction -/)
  (latexEnv := "lemma")]
lemma finite_prefix_modification_preserves_rationality_and_growth
    (d : ℕ) (w a : ℕ → ℕ) (c C : ℝ)
    (ha_pos : positive_int_seq a)
    (ha_eventually_strict : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a n < a (n + 1))
    (hgrowth : Filter.Tendsto (fun n : ℕ => growth_gauge a c n) Filter.atTop (nhds C))
    (hrat : ∃ q : ℚ, weighted_series a (fun _ : ℕ => 1) w d = (q : ℝ)) :
    ∃ a' : ℕ → ℕ, positive_int_seq a' ∧ StrictMono a' ∧
      Filter.Tendsto (fun n : ℕ => growth_gauge a' c n) Filter.atTop (nhds C) ∧
      ∃ q : ℚ, weighted_series a' (fun _ : ℕ => 1) w d = (q : ℝ) := by
  sorry

@[blueprint "lem:general-rational-construction"
  (statement := /-- Let $c$ be the unique positive root of the construction polynomial
    $\widetilde P_{\mathbf w}$.  For every $C>1$ there is a strictly increasing positive
    integer sequence $a_n$ with $a_n^{1/c^n}\to C$ such that the corresponding weighted
    all-numerator-one series is rational. -/)
  (proof := /-- The endpoint sequences supplied by
    \cref{lem:constructed-bounds-satisfy-interval-hypotheses} satisfy the hypotheses of
    \cref{lem:interval-family-contains-rational}, so one obtains a sequence in the band with
    rational sum and growth limit $C$.  This sequence is eventually strictly increasing, and
    \cref{lem:finite-prefix-modification-preserves-rationality-and-growth} corrects the finite
    initial block without changing the limiting growth or rationality. -/)
  (title := /-- General rational construction -/)
  (latexEnv := "lemma")]
lemma general_rational_construction
    (d : ℕ) (w : ℕ → ℕ) (c C : ℝ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hc : is_unique_positive_root (construction_root_polynomial w d) c)
    (hC : 1 < C) :
    ∃ a : ℕ → ℕ, positive_int_seq a ∧ StrictMono a ∧
      Filter.Tendsto (fun n : ℕ => growth_gauge a c n) Filter.atTop (nhds C) ∧
      ∃ q : ℚ, weighted_series a (fun _ : ℕ => 1) w d = (q : ℝ) := by
  sorry_using [constructed_bounds_satisfy_interval_hypotheses,
    interval_family_contains_rational, finite_prefix_modification_preserves_rationality_and_growth]

@[blueprint "lem:all-ones-construction-root-identification"
  (statement := /-- For the all-ones weight vector, the construction polynomial
    $\widetilde P_{\mathbf w}$ is again $x^d-x^{d-1}-1$.  Thus the construction root is the
    same number $\psi$ appearing in the sharp theorem. -/)
  (proof := /-- The identity
    $(x-1)\sum_{j=0}^{d-1}x^j=x^d-1$ converts the construction polynomial for all-one weights
    into $x^d-x^{d-1}-1$, exactly the equation in the sharp root condition. -/)
  (title := /-- All-ones construction root identification -/)
  (latexEnv := "lemma")]
lemma all_ones_construction_root_identification
    (d : ℕ) (ψ : ℝ)
    (hd : 0 < d)
    (hψ : sharp_root_condition d ψ) :
    is_unique_positive_root (construction_root_polynomial (fun _ : ℕ => 1) d) ψ := by
  sorry

@[blueprint "lem:sharp-negative-from-construction"
  (statement := /-- The sharp negative theorem follows from the general construction by taking
    every weight equal to one. -/)
  (proof := /-- The construction root is identified with the sharp root by
    \cref{lem:all-ones-construction-root-identification}.  Applying
    \cref{lem:general-rational-construction} with all weights equal to one yields a strictly
    increasing sequence whose all-ones weighted series is rational.  Finally
    \cref{lem:all-ones-weighted-series-eq-window-series} identifies this weighted series with
    the unweighted window series. -/)
  (title := /-- Sharp negative theorem from the construction -/)
  (latexEnv := "lemma")]
lemma sharp_negative_from_construction
    (d : ℕ) (ψ C : ℝ)
    (hd : 0 < d)
    (hψ : sharp_root_condition d ψ)
    (hC : 1 < C) :
    ∃ a : ℕ → ℕ, positive_int_seq a ∧ StrictMono a ∧
      Filter.Tendsto (fun n : ℕ => growth_gauge a ψ n) Filter.atTop (nhds C) ∧
      ∃ q : ℚ, window_series a d = (q : ℝ) := by
  sorry_using [all_ones_construction_root_identification, general_rational_construction,
    all_ones_weighted_series_eq_window_series]

@[blueprint "thm:erdos1051-sharp-negative"
  (statement := /-- Fix a positive integer $d$ and let $\psi>1$ be the unique positive
    solution of $\psi^d=\psi^{d-1}+1$.  For every $C>1$ there exists a strictly increasing
    sequence of positive integers $a_n$ satisfying $a_n^{1/\psi^n}\to C$ such that
    \[
      \sum_{n=0}^{\infty}\frac{1}{a_n a_{n+1}\cdots a_{n+d-1}}
    \]
    is rational. -/)
  (proof := /-- This is exactly \cref{lem:sharp-negative-from-construction}. -/)
  (title := /-- Sharp negative unweighted theorem -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_negative
    (d : ℕ) (ψ C : ℝ)
    (hd : 0 < d)
    (hψ : sharp_root_condition d ψ)
    (hC : 1 < C) :
    ∃ a : ℕ → ℕ, positive_int_seq a ∧ StrictMono a ∧
      Filter.Tendsto (fun n : ℕ => growth_gauge a ψ n) Filter.atTop (nhds C) ∧
      ∃ q : ℚ, window_series a d = (q : ℝ) := by
  sorry_using [sharp_negative_from_construction]
