import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Data.Real.Sqrt
import Architect

set_option linter.all false
set_option maxHeartbeats 0

open scoped BigOperators

@[blueprint "def:shifted-weighted-denom"
  (statement := /--
  For a length $d$ weight vector $w$ and a sequence $a$, the shifted weighted
  denominator at the index $n$ is
  $$\prod_{j=0}^{d-1} a_{n+j}^{w_j}.$$
  The Lean indexing begins at $0$, so this definition represents the paper's
  product after the harmless shift from sequences indexed by positive integers
  to sequences indexed by natural numbers.
  -/)
  (title := /-- Shifted weighted denominators -/)
  (latexEnv := "definition")]
def shifted_weighted_denom (d : ℕ) (w a : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.range d).prod fun j : ℕ => a (n + j) ^ w j

@[blueprint "def:weighted-series"
  (statement := /--
  The weighted series associated to $d$, $w$, $a$, and $b$ is
  $$\sum_{n=0}^{\infty}\frac{b_n}{\prod_{j=0}^{d-1}a_{n+j}^{w_j}}.$$
  This is the zero-based version of the series appearing in the paper.
  -/)
  (title := /-- Weighted product series -/)
  (latexEnv := "definition")]
noncomputable def weighted_series (d : ℕ) (w a b : ℕ → ℕ) : ℝ :=
  tsum fun n : ℕ => (b n : ℝ) / (shifted_weighted_denom d w a n : ℝ)

@[blueprint "def:consecutive-series"
  (statement := /--
  The all-ones specialization of the weighted series is
  $$\sum_{n=0}^{\infty}\frac{1}{a_n a_{n+1}\cdots a_{n+d-1}}.$$
  -/)
  (title := /-- Consecutive reciprocal product series -/)
  (latexEnv := "definition")]
noncomputable def consecutive_series (d : ℕ) (a : ℕ → ℕ) : ℝ :=
  weighted_series d (fun _ : ℕ => 1) a (fun _ : ℕ => 1)

@[blueprint "def:power-growth-term"
  (statement := /--
  For a base $c>1$, the normalized growth term of a positive integer sequence
  $a$ is $a_n^{1/c^n}$.
  -/)
  (title := /-- Normalized power-growth term -/)
  (latexEnv := "definition")]
noncomputable def power_growth_term (a : ℕ → ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  (a n : ℝ) ^ ((1 : ℝ) / c ^ n)

@[blueprint "def:power-growth-tendsto-infty"
  (statement := /--
  The predicate $a_n^{1/c^n}\to\infty$ is expressed as convergence along
  `Filter.atTop` to `Filter.atTop`.
  -/)
  (title := /-- Divergent normalized growth -/)
  (latexEnv := "definition")]
def power_growth_tendsto_infty (a : ℕ → ℕ) (c : ℝ) : Prop :=
  Filter.Tendsto (fun n : ℕ => power_growth_term a c n) Filter.atTop Filter.atTop

@[blueprint "def:power-growth-tendsto"
  (statement := /--
  The predicate $a_n^{1/c^n}\to C$ is expressed as convergence along
  `Filter.atTop` to the neighborhood filter of $C$.
  -/)
  (title := /-- Finite normalized growth limit -/)
  (latexEnv := "definition")]
def power_growth_tendsto (a : ℕ → ℕ) (c C : ℝ) : Prop :=
  Filter.Tendsto (fun n : ℕ => power_growth_term a c n) Filter.atTop (nhds C)

@[blueprint "def:power-growth-frequently-unbounded"
  (statement := /--
  The predicate $\limsup_{n\to\infty}a_n^{1/c^n}=\infty$ is encoded by saying
  that every real level is reached for arbitrarily large indices.
  -/)
  (title := /-- Frequently unbounded normalized growth -/)
  (latexEnv := "definition")]
def power_growth_frequently_unbounded (a : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ R : ℝ, Filter.Frequently (fun n : ℕ => R ≤ power_growth_term a c n) Filter.atTop

@[blueprint "def:power-growth-eventually-above-one"
  (statement := /--
  The condition $\liminf_{n\to\infty}a_n^{1/c^n}>1$ is represented by the
  existence of a constant $B>1$ such that $a_n^{1/c^n}\ge B$ for all
  sufficiently large $n$.
  -/)
  (title := /-- Eventual lower growth above one -/)
  (latexEnv := "definition")]
def power_growth_eventually_above_one (a : ℕ → ℕ) (c : ℝ) : Prop :=
  ∃ B : ℝ,
    1 < B ∧ Filter.Eventually (fun n : ℕ => B ≤ power_growth_term a c n) Filter.atTop

@[blueprint "def:is-weight-maximum"
  (statement := /--
  The integer $W$ is the maximum of the finite weight list $w_0,\ldots,w_{d-1}$
  if every listed weight is at most $W$ and some listed weight is equal to $W$.
  -/)
  (title := /-- Maximum weight predicate -/)
  (latexEnv := "definition")]
def is_weight_maximum (d : ℕ) (w : ℕ → ℕ) (W : ℕ) : Prop :=
  (∀ j : ℕ, j < d → w j ≤ W) ∧ ∃ j : ℕ, j < d ∧ w j = W

@[blueprint "def:weighted-root-equation"
  (statement := /--
  The weighted root equation is
  $$(c-1)\sum_{j=0}^{d-1}w_jc^j=Wc^{d-1}.$$
  -/)
  (title := /-- Weighted root equation -/)
  (latexEnv := "definition")]
noncomputable def weighted_root_equation (d : ℕ) (w : ℕ → ℕ) (W : ℕ) (c : ℝ) : Prop :=
  (c - 1) * ((Finset.range d).sum fun j : ℕ => (w j : ℝ) * c ^ j) =
    (W : ℝ) * c ^ (d - 1)

@[blueprint "def:is-weighted-root"
  (statement := /--
  A positive weighted root is a real number $c>1$ satisfying the weighted root
  equation.
  -/)
  (title := /-- Positive weighted root -/)
  (latexEnv := "definition")]
noncomputable def is_weighted_root (d : ℕ) (w : ℕ → ℕ) (W : ℕ) (c : ℝ) : Prop :=
  1 < c ∧ weighted_root_equation d w W c

@[blueprint "def:is-unique-weighted-positive-root"
  (statement := /--
  The number $c$ is the unique positive root singled out in the weighted
  theorem if it is a positive weighted root and every positive solution of the
  same equation is equal to $c$.
  -/)
  (title := /-- Unique positive weighted root -/)
  (latexEnv := "definition")]
noncomputable def is_unique_weighted_positive_root
    (d : ℕ) (w : ℕ → ℕ) (W : ℕ) (c : ℝ) : Prop :=
  is_weighted_root d w W c ∧
    ∀ x : ℝ, 0 < x → weighted_root_equation d w W x → x = c

@[blueprint "def:tilde-weighted-root-equation"
  (statement := /--
  The counterexample construction uses the modified equation
  $$(c-1)\sum_{j=0}^{d-1}w_jc^j=c^{d-1}.$$
  -/)
  (title := /-- Tilde weighted root equation -/)
  (latexEnv := "definition")]
noncomputable def tilde_weighted_root_equation (d : ℕ) (w : ℕ → ℕ) (c : ℝ) : Prop :=
  (c - 1) * ((Finset.range d).sum fun j : ℕ => (w j : ℝ) * c ^ j) =
    c ^ (d - 1)

@[blueprint "def:is-tilde-weighted-largest-root"
  (statement := /--
  The number $c$ is the largest positive root of the modified polynomial if it
  is a positive solution of the tilde equation and every other positive
  solution is at most $c$.
  -/)
  (title := /-- Largest tilde weighted root -/)
  (latexEnv := "definition")]
noncomputable def is_tilde_weighted_largest_root (d : ℕ) (w : ℕ → ℕ) (c : ℝ) : Prop :=
  0 < c ∧ tilde_weighted_root_equation d w c ∧
    ∀ x : ℝ, 0 < x → tilde_weighted_root_equation d w x → x ≤ c

@[blueprint "def:is-all-ones-root"
  (statement := /--
  In the all-ones theorem, $\psi$ is the unique positive solution of
  $\psi^d=\psi^{d-1}+1$.
  -/)
  (title := /-- The all-ones characteristic root -/)
  (latexEnv := "definition")]
noncomputable def is_all_ones_root (d : ℕ) (ψ : ℝ) : Prop :=
  0 < d ∧ 1 < ψ ∧ ψ ^ d = ψ ^ (d - 1) + 1 ∧
    ∀ x : ℝ, 0 < x → x ^ d = x ^ (d - 1) + 1 → x = ψ

@[blueprint "def:clearing-product"
  (statement := /--
  The clearing product for the first $N+1$ shifted weighted terms is
  $$\prod_{k=0}^{N+d-1} a_k^W.$$
  It contains every factor that can occur in the denominators of those terms,
  with exponent large enough to dominate each weight.
  -/)
  (title := /-- Denominator clearing product -/)
  (latexEnv := "definition")]
def clearing_product (d W : ℕ) (a : ℕ → ℕ) (N : ℕ) : ℕ :=
  (Finset.range (N + d)).prod fun k : ℕ => a k ^ W

@[blueprint "def:weighted-tail"
  (statement := /--
  The tail after the index $N$ is
  $$\sum_{t=0}^{\infty}\frac{b_{N+1+t}}
  {\prod_{j=0}^{d-1}a_{N+1+t+j}^{w_j}}.$$
  -/)
  (title := /-- Weighted series tail -/)
  (latexEnv := "definition")]
noncomputable def weighted_tail (d : ℕ) (w a b : ℕ → ℕ) (N : ℕ) : ℝ :=
  tsum fun t : ℕ =>
    (b (N + 1 + t) : ℝ) / (shifted_weighted_denom d w a (N + 1 + t) : ℝ)

@[blueprint "def:log-scale"
  (statement := /--
  The logarithmic scale used in the peak argument is
  $$\mu_n=\frac{\log a_n}{c^n}.$$
  -/)
  (title := /-- Logarithmic normalized scale -/)
  (latexEnv := "definition")]
noncomputable def log_scale (a : ℕ → ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  Real.log (a n : ℝ) / c ^ n

@[blueprint "def:negative-window-gap-term"
  (statement := /--
  For two bounding sequences $\beta\le\gamma$, the gap term in the interval
  construction is
  $$\left(\prod_{j=0}^{d-2}\left(\frac{\beta_{n+j}}
  {\gamma_{n+j+1}}\right)^{w_j}\right)
  \left(\frac{\beta_{n+d-1}}{\beta_{n+d}}\right)^{w_{d-1}}
  \beta_{n+d-1}.$$
  -/)
  (title := /-- Gap term for the interval construction -/)
  (latexEnv := "definition")]
noncomputable def negative_window_gap_term
    (d : ℕ) (w β γ : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((Finset.range (d - 1)).prod
      fun j : ℕ => ((β (n + j) : ℝ) / (γ (n + j + 1) : ℝ)) ^ w j) *
    (((β (n + d - 1) : ℝ) / (β (n + d) : ℝ)) ^ w (d - 1)) *
      (β (n + d - 1) : ℝ)

@[blueprint "def:negative-window-admissible"
  (statement := /--
  The bounding sequences $\beta$ and $\gamma$ are admissible for the negative
  interval construction if they are positive integer windows, the lower-window
  reciprocal series converges, the ratio $\beta_n/\gamma_n$ tends to zero, and
  the gap term tends to infinity.
  -/)
  (title := /-- Admissible negative construction windows -/)
  (latexEnv := "definition")]
noncomputable def negative_window_admissible
    (d : ℕ) (w β γ : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, 0 < β n ∧ β n ≤ γ n) ∧
    Summable (fun n : ℕ => (1 : ℝ) / (shifted_weighted_denom d w β n : ℝ)) ∧
      Filter.Tendsto (fun n : ℕ => (β n : ℝ) / (γ n : ℝ)) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n : ℕ => negative_window_gap_term d w β γ n) Filter.atTop Filter.atTop

@[blueprint "def:golden-ratio"
  (statement := /--
  The golden ratio is $\varphi=(1+\sqrt 5)/2$.
  -/)
  (title := /-- The golden ratio -/)
  (latexEnv := "definition")]
noncomputable def golden_ratio : ℝ :=
  (1 + Real.sqrt 5) / 2

@[blueprint "lem:tendsto-growth-to-frequently-unbounded"
  (statement := /--
  If $a_n^{1/c^n}\to\infty$, then every real level is reached by
  $a_n^{1/c^n}$ for arbitrarily large $n$.
  -/)
  (proof := /--
  This is the defining property of convergence to `Filter.atTop`: for each real
  threshold $R$, the set of indices at which $a_n^{1/c^n}\ge R$ is eventually
  nonempty above every prescribed index. Hence the threshold condition holds
  frequently along `Filter.atTop`.
  -/)
  (title := /-- Divergence implies frequent unboundedness -/)
  (latexEnv := "lemma")]
lemma tendsto_growth_to_frequently_unbounded
    (a : ℕ → ℕ) (c : ℝ)
    (h : power_growth_tendsto_infty a c) :
    power_growth_frequently_unbounded a c := by sorry

@[blueprint "lem:mahler-irrationality-criterion-real-terms"
  (statement := /--
  Let $u_n\ge0$ be real terms with infinitely many positive terms, let
  $S=\sum_n u_n$, and let $D_N$ be positive integers such that
  $D_N\sum_{n=0}^N u_n$ is an integer for every $N$. If along a sequence of
  indices the scaled tails $D_N\sum_{n>N}u_n$ become arbitrarily small, then
  $S$ is irrational.
  -/)
  (proof := /--
  If $S=p/q$ were rational in lowest terms, then for every $N$ the number
  $D_N(S-\sum_{n=0}^Nu_n)$ would be a positive rational whose denominator
  divides $q$. It would therefore be at least $1/q$. This contradicts the
  assumed existence of arbitrarily small positive scaled tails.
  -/)
  (title := /-- Mahler's elementary irrationality criterion -/)
  (latexEnv := "lemma")]
lemma mahler_irrationality_criterion_real_terms
    (u : ℕ → ℝ) (D : ℕ → ℕ) (S : ℝ)
    (hu_nonneg : ∀ n : ℕ, 0 ≤ u n)
    (hu_pos_frequently : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < u n)
    (hS : S = tsum u)
    (hD_pos : ∀ N : ℕ, 0 < D N)
    (hD_int : ∀ N : ℕ,
      ∃ m : ℤ, (D N : ℝ) * ((Finset.range (N + 1)).sum fun n : ℕ => u n) = (m : ℝ))
    (htail_small : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, (D N : ℝ) * (tsum fun t : ℕ => u (N + 1 + t)) < ε) :
    Irrational S := by sorry

@[blueprint "lem:borel-peak-lemma"
  (statement := /--
  Let $\delta_n>0$ be summable and let $\mu_n>0$ be unbounded above in the
  frequent sense. Then there are arbitrarily large $m$ such that
  $$\mu_{m+1}>(1+\delta_m)\mu_n\qquad\text{for all }n\le m.$$
  -/)
  (proof := /--
  If only finitely many such indices existed, then after the last one every
  subsequent value of $\mu$ would be bounded by the previous running maximum
  multiplied by the corresponding factor $1+\delta_k$. Iterating this estimate
  bounds all later values by a fixed earlier maximum times
  $\prod_k(1+\delta_k)$. Since $\sum_k\delta_k<\infty$, this product is finite,
  contradicting the assumed unboundedness of $\mu$.
  -/)
  (title := /-- Borel-Erdos peak lemma -/)
  (latexEnv := "lemma")]
lemma borel_peak_lemma
    (δ μ : ℕ → ℝ)
    (hδ_pos : ∀ n : ℕ, 0 < δ n)
    (hδ_sum : Summable δ)
    (hμ_pos : ∀ n : ℕ, 0 < μ n)
    (hμ_unbounded : ∀ R : ℝ, Filter.Frequently (fun n : ℕ => R ≤ μ n) Filter.atTop) :
    Filter.Frequently
      (fun m : ℕ => ∀ n : ℕ, n ≤ m → (1 + δ m) * μ n < μ (m + 1))
      Filter.atTop := by sorry

@[blueprint "lem:integral-weighted-pattern-polynomial"
  (statement := /--
  Suppose $x_n$ is monotone, $0\le y_n\le(n+1)^\eta$, $\eta<\tau$, and
  $x_n\ge(n+1)^{1+\tau}$ for all $n$. Then the tails of
  $\sum y_n/x_n$ satisfy the polynomial dyadic-block estimate
  $$\sum_{t=0}^{\infty}\frac{y_{Q+t}}{x_{Q+t}}
  \ll x_Q^{-(\tau-\eta)/(1+\tau)}.$$
  -/)
  (proof := /--
  Split the indices $k\ge Q$ into dyadic blocks according to the size of
  $x_k/x_Q$. Monotonicity of $x$ bounds the number of indices in each block,
  while the growth assumption on $y_k$ bounds the total numerator over that
  block. Summing the resulting geometric majorant gives the stated exponent
  $(\tau-\eta)/(1+\tau)$.
  -/)
  (title := /-- Polynomial dyadic-block tail estimate -/)
  (latexEnv := "lemma")]
lemma integral_weighted_pattern_polynomial
    (x y : ℕ → ℝ) (η τ : ℝ)
    (hx_mono : Monotone x)
    (hy_nonneg : ∀ k : ℕ, 0 ≤ y k)
    (hy_growth : ∀ k : ℕ, y k ≤ ((k : ℝ) + 1) ^ η)
    (hητ : η < τ)
    (hx_growth : ∀ k : ℕ, ((k : ℝ) + 1) ^ (1 + τ) ≤ x k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ Q : ℕ,
        (tsum fun t : ℕ => y (Q + t) / x (Q + t)) ≤
          C / (x Q) ^ ((τ - η) / (1 + τ)) := by sorry

@[blueprint "lem:integral-weighted-pattern-exponential"
  (statement := /--
  Suppose $x_n$ is monotone, $0\le y_n\le(n+1)^\eta$, and $x_n\ge e^n$ for all
  $n$. Then
  $$\sum_{t=0}^{\infty}\frac{y_{Q+t}}{x_{Q+t}}
  \ll \frac{(\log x_Q)^{1+\eta}}{x_Q}.$$
  -/)
  (proof := /--
  The same dyadic decomposition as in the polynomial estimate is used. In a
  dyadic block, the exponential lower bound on $x_k$ forces all contributing
  indices $k$ to be at most logarithmic in the block size. Therefore the total
  numerator in the block is bounded by a fixed power of the logarithm, and the
  dyadic sum gives the displayed estimate.
  -/)
  (title := /-- Exponential dyadic-block tail estimate -/)
  (latexEnv := "lemma")]
lemma integral_weighted_pattern_exponential
    (x y : ℕ → ℝ) (η : ℝ)
    (hx_mono : Monotone x)
    (hy_nonneg : ∀ k : ℕ, 0 ≤ y k)
    (hy_growth : ∀ k : ℕ, y k ≤ ((k : ℝ) + 1) ^ η)
    (hx_growth : ∀ k : ℕ, Real.exp (k : ℝ) ≤ x k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ Q : ℕ,
        (tsum fun t : ℕ => y (Q + t) / x (Q + t)) ≤
          C * (Real.log (x Q)) ^ (1 + η) / x Q := by sorry

@[blueprint "lem:local-peak-product-bound"
  (statement := /--
  Let $P,Q$ satisfy $Q\ge P+d-2$. If $Q+1$ is a local peak for the logarithmic
  scale $\mu_n=\log(a_n)/c^n$ with multiplicative slack
  $1+((Q+1)^2)^{-1}$, then
  $$\frac{(a_Pa_{P+1}\cdots a_Q)^W}
  {a_{Q-d+2}^{w_0}\cdots a_{Q+1}^{w_{d-1}}}
  \le a_{Q+1}^{-1/((Q+1)^2+1)}.$$
  -/)
  (proof := /--
  The weighted root identity gives
  $W\sum_{k=P}^Qc^k\le c^{Q-d+2}\sum_{j=0}^{d-1}w_jc^j$. Taking logarithms of
  the displayed quotient and writing them in terms of the values $\mu_k$, the
  local peak hypothesis bounds every $\mu_k$ with $P\le k\le Q$ by
  $\mu_{Q+1}/(1+((Q+1)^2)^{-1})$. After substituting the root identity, the
  logarithm is at most $-c^{Q+1}\mu_{Q+1}/((Q+1)^2+1)$, which exponentiates to
  the asserted estimate.
  -/)
  (title := /-- Local peak product estimate -/)
  (latexEnv := "lemma")]
lemma local_peak_product_bound
    (d W P Q : ℕ) (w a : ℕ → ℕ) (c : ℝ)
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (hroot : is_unique_weighted_positive_root d w W c)
    (ha_pos : ∀ n : ℕ, 0 < a n)
    (hQ : P + d ≤ Q + 2)
    (hpeak : ∀ k : ℕ, P ≤ k → k ≤ Q →
      log_scale a c k <
        log_scale a c (Q + 1) /
          (1 + 1 / (((Q : ℝ) + 1) ^ 2))) :
    ((((Finset.Icc P Q).prod fun k : ℕ => a k ^ W) : ℕ) : ℝ) /
        (shifted_weighted_denom d w a (Q + 1 - (d - 1)) : ℝ) ≤
      ((1 : ℝ) / (a (Q + 1) : ℝ)) ^
        (1 / ((((Q : ℝ) + 1) ^ 2) + 1)) := by sorry

@[blueprint "lem:weighted-tail-scaled-liminf-zero"
  (statement := /--
  Under the hypotheses of the weighted irrationality theorem, the scaled tails
  satisfy
  $$\liminf_{N\to\infty}D_N
  \sum_{n>N}\frac{b_n}{a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}}}=0,$$
  where $D_N=\prod_{k=0}^{N+d-1}a_k^W$.
  -/)
  (proof := /--
  Apply \cref{lem:borel-peak-lemma} to
  $\mu_n=\log(a_n)/c^n$ and $\delta_n=(n+1)^{-2}$ to obtain infinitely many
  peak indices. The proof then divides into the three cases of the source
  argument. If the next denominator is at least a fixed power of $D_N$, the
  polynomial estimate \cref{lem:integral-weighted-pattern-polynomial} makes
  $D_N$ times the tail tend to zero. If $a_n\ge e^n$ throughout a tail, the
  exponential estimate \cref{lem:integral-weighted-pattern-exponential} and
  the peak inequality \cref{lem:local-peak-product-bound} give exponential
  decay at the peak indices. In the remaining case, choose the last index $P$
  with $a_P<e^P$, take the first subsequent local peak $Q$, split the tail at
  the ambient peak $R$, and estimate the first piece by
  \cref{lem:integral-weighted-pattern-exponential} and
  \cref{lem:local-peak-product-bound}, while the second piece is controlled by
  \cref{lem:integral-weighted-pattern-polynomial}. Both pieces tend to zero.
  -/)
  (title := /-- Vanishing liminf of scaled weighted tails -/)
  (latexEnv := "lemma")]
lemma weighted_tail_scaled_liminf_zero
    (d W : ℕ) (w a b : ℕ → ℕ) (c η τ : ℝ)
    (hd : 0 < d)
    (hw_last : 1 ≤ w (d - 1))
    (hW : is_weight_maximum d w W)
    (hroot : is_unique_weighted_positive_root d w W c)
    (ha_pos : ∀ n : ℕ, 0 < a n)
    (hb_pos : ∀ n : ℕ, 0 < b n)
    (ha_mono : Monotone a)
    (hη_pos : 0 < η)
    (hητ : η < τ)
    (hb_growth : ∀ n : ℕ, (b n : ℝ) ≤ ((n : ℝ) + 1) ^ η)
    (hden_growth : ∀ n : ℕ,
      ((n : ℝ) + 1) ^ (1 + τ) ≤ (shifted_weighted_denom d w a n : ℝ))
    (hlimsup : power_growth_frequently_unbounded a c) :
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, (clearing_product d W a N : ℝ) * weighted_tail d w a b N < ε := by
  sorry_using [borel_peak_lemma, integral_weighted_pattern_polynomial,
    integral_weighted_pattern_exponential, local_peak_product_bound]

@[blueprint "lem:weighted-partial-sums-integral"
  (statement := /--
  Under the weight-maximum hypothesis, the clearing product $D_N$ clears all
  denominators in the first $N+1$ weighted terms. Hence
  $$D_N\sum_{n=0}^N\frac{b_n}{a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}}}$$
  is an integer.
  -/)
  (proof := /--
  For each term with $0\le n\le N$, every denominator factor
  $a_{n+j}^{w_j}$ occurs among the factors of
  $D_N=\prod_{k=0}^{N+d-1}a_k^W$, and $w_j\le W$ by the maximum hypothesis.
  Therefore the denominator divides $D_N$. Multiplying each rational term by
  $D_N$ gives an integer, and the finite sum of these integers is an integer.
  -/)
  (title := /-- Clearing the weighted partial denominators -/)
  (latexEnv := "lemma")]
lemma weighted_partial_sums_integral
    (d W : ℕ) (w a b : ℕ → ℕ)
    (hW : is_weight_maximum d w W) :
    ∀ N : ℕ,
      ∃ m : ℤ,
        (clearing_product d W a N : ℝ) *
          ((Finset.range (N + 1)).sum fun n : ℕ =>
            (b n : ℝ) / (shifted_weighted_denom d w a n : ℝ)) = (m : ℝ) := by sorry

@[blueprint "thm:erdos1051-gen"
  (statement := /--
  Fix a positive integer $d$ and non-negative integer weights
  $w_0,\ldots,w_{d-1}$ with $w_{d-1}\ge1$. Let $W$ be their maximum and let
  $c$ be the unique positive real root of
  $$(c-1)\sum_{j=0}^{d-1}w_jc^j=Wc^{d-1}.$$
  Let $a_n$ and $b_n$ be positive integer sequences, with $a_n$ monotone
  non-decreasing. If there exist real numbers $0<\eta<\tau$ such that
  $b_n\le(n+1)^\eta$ and
  $a_n^{w_0}a_{n+1}^{w_1}\cdots a_{n+d-1}^{w_{d-1}}\ge(n+1)^{1+\tau}$
  for all $n$, and if $a_n^{1/c^n}$ is frequently unbounded, then the weighted
  series is irrational.
  -/)
  (proof := /--
  Let $u_n=b_n/(a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}})$ and
  $D_N=\prod_{k=0}^{N+d-1}a_k^W$. The denominator-clearing assertion
  \cref{lem:weighted-partial-sums-integral} shows that
  $D_N\sum_{n=0}^Nu_n$ is integral for every $N$. The analytic estimate
  \cref{lem:weighted-tail-scaled-liminf-zero} gives arbitrarily small values
  of $D_N\sum_{n>N}u_n$. Since all terms are non-negative and infinitely many
  are positive, Mahler's criterion \cref{lem:mahler-irrationality-criterion-real-terms}
  applies and proves the irrationality of the weighted series.
  -/)
  (title := /-- Weighted irrationality theorem -/)
  (latexEnv := "theorem")]
theorem erdos1051_gen
    (d W : ℕ) (w a b : ℕ → ℕ) (c η τ : ℝ)
    (hd : 0 < d)
    (hw_last : 1 ≤ w (d - 1))
    (hW : is_weight_maximum d w W)
    (hroot : is_unique_weighted_positive_root d w W c)
    (ha_pos : ∀ n : ℕ, 0 < a n)
    (hb_pos : ∀ n : ℕ, 0 < b n)
    (ha_mono : Monotone a)
    (hη_pos : 0 < η)
    (hητ : η < τ)
    (hb_growth : ∀ n : ℕ, (b n : ℝ) ≤ ((n : ℝ) + 1) ^ η)
    (hden_growth : ∀ n : ℕ,
      ((n : ℝ) + 1) ^ (1 + τ) ≤ (shifted_weighted_denom d w a n : ℝ))
    (hlimsup : power_growth_frequently_unbounded a c) :
    Irrational (weighted_series d w a b) := by
  sorry_using [weighted_partial_sums_integral, weighted_tail_scaled_liminf_zero,
    mahler_irrationality_criterion_real_terms]

@[blueprint "lem:all-ones-weighted-root-equation"
  (statement := /--
  If $\psi$ is the unique positive solution of
  $\psi^d=\psi^{d-1}+1$, then $\psi$ is the unique positive weighted root for
  the all-ones weight vector and $W=1$.
  -/)
  (proof := /--
  With $w_j=1$ for all $j$, the geometric identity
  $(\psi-1)(1+\psi+\cdots+\psi^{d-1})=\psi^d-1$ converts the weighted root
  equation into $\psi^d-1=\psi^{d-1}$. This is precisely
  $\psi^d=\psi^{d-1}+1$, and uniqueness is inherited from the defining
  uniqueness of $\psi$.
  -/)
  (title := /-- All-ones root as a weighted root -/)
  (latexEnv := "lemma")]
lemma all_ones_weighted_root_equation
    (d : ℕ) (ψ : ℝ)
    (hψ : is_all_ones_root d ψ) :
    is_unique_weighted_positive_root d (fun _ : ℕ => 1) 1 ψ := by sorry

@[blueprint "lem:all-ones-tilde-root-equation"
  (statement := /--
  If $\psi$ is the unique positive solution of
  $\psi^d=\psi^{d-1}+1$, then $\psi$ is the largest positive root of the
  modified all-ones polynomial
  $$(x-1)(1+x+\cdots+x^{d-1})-x^{d-1}.$$
  -/)
  (proof := /--
  For the all-ones vector the tilde equation is again
  $(x-1)(1+x+\cdots+x^{d-1})=x^{d-1}$, equivalently
  $x^d=x^{d-1}+1$. The assumed uniqueness of the positive solution therefore
  implies that $\psi$ is the largest positive solution.
  -/)
  (title := /-- All-ones root as the tilde root -/)
  (latexEnv := "lemma")]
lemma all_ones_tilde_root_equation
    (d : ℕ) (ψ : ℝ)
    (hψ : is_all_ones_root d ψ) :
    is_tilde_weighted_largest_root d (fun _ : ℕ => 1) ψ := by sorry

@[blueprint "lem:all-ones-irrational-from-weighted-theorem"
  (statement := /--
  Let $d>0$ and let $\psi$ be the all-ones characteristic root. If $a_n$ is a
  positive monotone integer sequence and $a_n^{1/\psi^n}\to\infty$, then the
  consecutive reciprocal product series is irrational.
  -/)
  (proof := /--
  By \cref{lem:all-ones-weighted-root-equation}, the all-ones root is the
  root required by the weighted theorem. The divergence assumption implies the
  frequent unboundedness condition by
  \cref{lem:tendsto-growth-to-frequently-unbounded}. After discarding a finite
  initial segment, the rapid growth supplies the polynomial denominator lower
  bound needed in \cref{thm:erdos1051-gen}; adding back finitely many rational
  terms cannot change irrationality. Applying \cref{thm:erdos1051-gen} to the
  tail with $w_j=1$ and $b_n=1$ proves the claim.
  -/)
  (title := /-- All-ones irrationality from the weighted theorem -/)
  (latexEnv := "lemma")]
lemma all_ones_irrational_from_weighted_theorem
    (d : ℕ) (ψ : ℝ) (a : ℕ → ℕ)
    (hd : 0 < d)
    (hψ : is_all_ones_root d ψ)
    (ha_pos : ∀ n : ℕ, 0 < a n)
    (ha_mono : Monotone a)
    (hgrowth : power_growth_tendsto_infty a ψ) :
    Irrational (consecutive_series d a) := by
  sorry_using [all_ones_weighted_root_equation, tendsto_growth_to_frequently_unbounded,
    erdos1051_gen]

@[blueprint "lem:negative-interval-selection-lemma"
  (statement := /--
  If $\beta$ and $\gamma$ are admissible windows for the negative construction,
  then among the sums obtained by choosing each $a_n$ in the interval
  $[\beta_n,\gamma_n]$ there is at least one rational value.
  -/)
  (proof := /--
  For a fixed finite prefix, compare the closed interval of possible tail sums
  obtained by placing all later variables at the upper endpoint with the
  interval obtained by placing all later variables at the lower endpoint. The
  admissibility gap condition ensures that, once the prefix is sufficiently
  long, the intervals associated with consecutive choices of the next integer
  overlap. Induction over the remaining coordinates shows that the full set of
  possible sums is a finite union of non-degenerate compact intervals. Such a
  union contains a rational number, giving the desired choice of the sequence.
  -/)
  (title := /-- Interval-selection lemma for rational sums -/)
  (latexEnv := "lemma")]
lemma negative_interval_selection_lemma
    (d : ℕ) (w β γ : ℕ → ℕ)
    (hd : 0 < d)
    (hw_last : 1 ≤ w (d - 1))
    (hwin : negative_window_admissible d w β γ) :
    ∃ a : ℕ → ℕ,
      (∀ n : ℕ, β n ≤ a n ∧ a n ≤ γ n) ∧
        ∃ q : ℚ, weighted_series d w a (fun _ : ℕ => 1) = (q : ℝ) := by sorry

@[blueprint "lem:tilde-root-produces-negative-windows"
  (statement := /--
  Let $c$ be the largest positive root of the tilde weighted polynomial and
  let $C>1$. There exist positive integer windows $\beta_n\le\gamma_n$ that are
  admissible for the interval-selection lemma, and every sequence chosen inside
  those windows satisfies $a_n^{1/c^n}\to C$.
  -/)
  (proof := /--
  Take
  $\beta_n=\lfloor C^{c^n+n^2+1}\rfloor$ and
  $\gamma_n=\lfloor C^{c^n+n^2+n}\rfloor$. The quotient
  $\beta_n/\gamma_n$ tends to zero, while the lower-window reciprocal series
  converges by the double-exponential growth. Substituting these choices into
  the admissibility gap term, the exponent is
  $\sum_jw_j(c^{n+j}-c^{n+j+1})+c^{n+d-1}+n^2+O(n)$, and the tilde root
  equation cancels the exponential part, leaving $n^2+O(n)\to\infty$. Finally,
  every intermediate choice $\beta_n\le a_n\le\gamma_n$ has normalized growth
  limit $C$.
  -/)
  (title := /-- Windows produced by the tilde root -/)
  (latexEnv := "lemma")]
lemma tilde_root_produces_negative_windows
    (d : ℕ) (w : ℕ → ℕ) (c C : ℝ)
    (hd : 0 < d)
    (hw_last : 1 ≤ w (d - 1))
    (htilde : is_tilde_weighted_largest_root d w c)
    (hC : 1 < C) :
    ∃ β γ : ℕ → ℕ,
      negative_window_admissible d w β γ ∧
        (∀ a : ℕ → ℕ,
          (∀ n : ℕ, β n ≤ a n ∧ a n ≤ γ n) → power_growth_tendsto a c C) := by sorry

@[blueprint "lem:weighted-rational-construction"
  (statement := /--
  Let $c$ be the largest positive root of the tilde weighted polynomial. For
  every $C>1$ there is a strictly increasing positive integer sequence $a_n$
  with $a_n^{1/c^n}\to C$ such that the weighted all-numerator-one series is
  rational.
  -/)
  (proof := /--
  Use \cref{lem:tilde-root-produces-negative-windows} to construct admissible
  windows $\beta\le\gamma$ with normalized limit $C$ for every sequence inside
  the windows. The interval-selection lemma
  \cref{lem:negative-interval-selection-lemma} then gives one such sequence
  whose weighted sum is rational. Since the windows grow double-exponentially,
  the selected sequence is eventually strictly increasing. Redefining finitely
  many initial terms to make the whole sequence strictly increasing changes the
  series by a rational finite sum and does not affect the normalized growth
  limit.
  -/)
  (title := /-- Rational counterexamples at the tilde-root growth rate -/)
  (latexEnv := "lemma")]
lemma weighted_rational_construction
    (d : ℕ) (w : ℕ → ℕ) (c C : ℝ)
    (hd : 0 < d)
    (hw_last : 1 ≤ w (d - 1))
    (htilde : is_tilde_weighted_largest_root d w c)
    (hC : 1 < C) :
    ∃ a : ℕ → ℕ,
      StrictMono a ∧
        (∀ n : ℕ, 0 < a n) ∧
          power_growth_tendsto a c C ∧
            ∃ q : ℚ, weighted_series d w a (fun _ : ℕ => 1) = (q : ℝ) := by
  sorry_using [tilde_root_produces_negative_windows, negative_interval_selection_lemma]

@[blueprint "thm:erdos1051-sharp-irrational"
  (statement := /--
  Fix $d>0$ and let $\psi>1$ be the unique positive solution of
  $\psi^d=\psi^{d-1}+1$. If $a_n$ is a positive monotone integer sequence with
  $a_n^{1/\psi^n}\to\infty$, then
  $$\sum_{n=0}^{\infty}\frac1{a_na_{n+1}\cdots a_{n+d-1}}$$
  is irrational.
  -/)
  (proof := /--
  This is exactly the all-ones bridge lemma
  \cref{lem:all-ones-irrational-from-weighted-theorem} applied to the given
  sequence and the characteristic root $\psi$.
  -/)
  (title := /-- Sharp all-ones irrationality statement -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_irrational
    (d : ℕ) (ψ : ℝ) (a : ℕ → ℕ)
    (hd : 0 < d)
    (hψ : is_all_ones_root d ψ)
    (ha_pos : ∀ n : ℕ, 0 < a n)
    (ha_mono : Monotone a)
    (hgrowth : power_growth_tendsto_infty a ψ) :
    Irrational (consecutive_series d a) := by
  sorry_using [all_ones_irrational_from_weighted_theorem]

@[blueprint "thm:erdos1051-sharp-counterexample"
  (statement := /--
  Fix $d>0$ and let $\psi>1$ be the unique positive solution of
  $\psi^d=\psi^{d-1}+1$. For every $C>1$ there is a strictly increasing
  positive integer sequence $a_n$ with $a_n^{1/\psi^n}\to C$ for which the
  consecutive reciprocal product series is rational.
  -/)
  (proof := /--
  The all-ones tilde root identification
  \cref{lem:all-ones-tilde-root-equation} converts $\psi$ into the root used
  by the negative construction. Applying
  \cref{lem:weighted-rational-construction} with $w_j=1$ gives a strictly
  increasing sequence with the prescribed normalized limit and rational
  all-ones weighted series, which is the consecutive product series by
  definition.
  -/)
  (title := /-- Sharp all-ones rational counterexamples -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_counterexample
    (d : ℕ) (ψ C : ℝ)
    (hd : 0 < d)
    (hψ : is_all_ones_root d ψ)
    (hC : 1 < C) :
    ∃ a : ℕ → ℕ,
      StrictMono a ∧
        (∀ n : ℕ, 0 < a n) ∧
          power_growth_tendsto a ψ C ∧
            ∃ q : ℚ, consecutive_series d a = (q : ℝ) := by
  sorry_using [all_ones_tilde_root_equation, weighted_rational_construction]

@[blueprint "thm:erdos1051-sharp"
  (statement := /--
  Fix $d>0$ and let $\psi>1$ be the unique positive solution of
  $\psi^d=\psi^{d-1}+1$. The all-ones reciprocal product series is irrational
  for every positive monotone integer sequence satisfying
  $a_n^{1/\psi^n}\to\infty$, and for every $C>1$ there is a strictly increasing
  positive integer sequence satisfying $a_n^{1/\psi^n}\to C$ for which the same
  series is rational.
  -/)
  (proof := /--
  The first assertion is \cref{thm:erdos1051-sharp-irrational}. The second
  assertion is \cref{thm:erdos1051-sharp-counterexample}. Combining these two
  results gives the two-part sharp theorem.
  -/)
  (title := /-- Sharp all-ones theorem -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp
    (d : ℕ) (ψ : ℝ)
    (hd : 0 < d)
    (hψ : is_all_ones_root d ψ) :
    (∀ a : ℕ → ℕ,
      (∀ n : ℕ, 0 < a n) → Monotone a → power_growth_tendsto_infty a ψ →
        Irrational (consecutive_series d a)) ∧
      (∀ C : ℝ, 1 < C →
        ∃ a : ℕ → ℕ,
          StrictMono a ∧
            (∀ n : ℕ, 0 < a n) ∧
              power_growth_tendsto a ψ C ∧
                ∃ q : ℚ, consecutive_series d a = (q : ℝ)) := by
  sorry_using [erdos1051_sharp_irrational, erdos1051_sharp_counterexample]

@[blueprint "lem:golden-ratio-is-all-ones-root-two"
  (statement := /--
  The golden ratio $\varphi=(1+\sqrt5)/2$ is the unique positive solution of
  $x^2=x+1$.
  -/)
  (proof := /--
  The quadratic equation $x^2=x+1$ is equivalent to
  $(2x-1)^2=5$. The positive solution is therefore $(1+\sqrt5)/2$, and the
  other root is negative. Hence the golden ratio is the unique positive root.
  -/)
  (title := /-- Golden ratio as the two-term characteristic root -/)
  (latexEnv := "lemma")]
lemma golden_ratio_is_all_ones_root_two :
    is_all_ones_root 2 golden_ratio := by sorry

@[blueprint "lem:original-growth-to-golden-growth"
  (statement := /--
  If $\liminf a_n^{1/2^n}>1$, then
  $a_n^{1/\varphi^n}\to\infty$, where $\varphi$ is the golden ratio.
  -/)
  (proof := /--
  Choose $B>1$ such that $a_n^{1/2^n}\ge B$ eventually. Since
  $\varphi<2$, the exponent ratio $(2/\varphi)^n$ tends to infinity, and for
  all sufficiently large $n$ one has
  $a_n^{1/\varphi^n}\ge B^{(2/\varphi)^n}$. The right-hand side tends to
  infinity, proving the desired divergence.
  -/)
  (title := /-- Base-two liminf growth implies golden-ratio divergence -/)
  (latexEnv := "lemma")]
lemma original_growth_to_golden_growth
    (a : ℕ → ℕ)
    (hgrowth : power_growth_eventually_above_one a 2) :
    power_growth_tendsto_infty a golden_ratio := by sorry

@[blueprint "thm:erdos1051-original"
  (statement := /--
  If $a_n$ is a strictly increasing sequence of positive integers satisfying
  $\liminf_{n\to\infty}a_n^{1/2^n}>1$, then
  $$\sum_{n=0}^{\infty}\frac1{a_na_{n+1}}$$
  is irrational.
  -/)
  (proof := /--
  By \cref{lem:golden-ratio-is-all-ones-root-two}, the golden ratio is the
  characteristic root for $d=2$. The growth conversion
  \cref{lem:original-growth-to-golden-growth} changes the base-two liminf
  hypothesis into the divergence hypothesis required by
  \cref{thm:erdos1051-sharp-irrational}. A strictly increasing sequence is
  monotone, so that theorem applies and proves the irrationality of the
  two-term reciprocal product series.
  -/)
  (title := /-- Erdos-Graham two-term question -/)
  (latexEnv := "theorem")]
theorem erdos1051_original
    (a : ℕ → ℕ)
    (ha_pos : ∀ n : ℕ, 0 < a n)
    (ha_strict : StrictMono a)
    (hgrowth : power_growth_eventually_above_one a 2) :
    Irrational (consecutive_series 2 a) := by
  sorry_using [golden_ratio_is_all_ones_root_two, original_growth_to_golden_growth,
    erdos1051_sharp_irrational]
