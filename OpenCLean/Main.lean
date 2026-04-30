import Mathlib
import Architect

set_option linter.all false
set_option maxHeartbeats 0

@[blueprint "def:positive-nat-sequence"
  (statement := /-- A sequence of natural numbers is positive if every term is a positive integer. -/)
  (title := /-- Positive integer sequence -/)
  (latexEnv := "definition")]
def positive_nat_sequence (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < a n

@[blueprint "def:strictly-increasing-positive-integer-sequence"
  (statement := /-- A sequence of natural numbers is a strictly increasing positive integer sequence if all its terms are positive and it is strictly increasing. -/)
  (title := /-- Strictly increasing positive sequence -/)
  (latexEnv := "definition")]
def strictly_increasing_positive_integer_sequence (a : ℕ → ℕ) : Prop :=
  positive_nat_sequence a ∧ StrictMono a

@[blueprint "def:weighted-denominator"
  (statement := /-- For weights $w_0,\ldots,w_{d-1}$ and a sequence $a$, the weighted denominator beginning at $n$ is
    $a_n^{w_0}a_{n+1}^{w_1}\cdots a_{n+d-1}^{w_{d-1}}$. -/)
  (title := /-- Weighted denominator -/)
  (latexEnv := "definition")]
noncomputable def weighted_denominator (a w : ℕ → ℕ) (d n : ℕ) : ℝ :=
  Finset.prod (Finset.range d) (fun j => ((a (n + j) : ℝ) ^ (w j)))

@[blueprint "def:weighted-series"
  (statement := /-- The weighted series is
    $\sum_{n=1}^{\infty} b_n/(a_n^{w_0}a_{n+1}^{w_1}\cdots a_{n+d-1}^{w_{d-1}})$,
    written with Lean's zero-indexed summation variable as a shifted `tsum`. -/)
  (title := /-- Weighted series -/)
  (latexEnv := "definition")]
noncomputable def weighted_series (a b w : ℕ → ℕ) (d : ℕ) : ℝ :=
  ∑' n : ℕ, (b (n + 1) : ℝ) / weighted_denominator a w d (n + 1)

@[blueprint "def:consecutive-denominator"
  (statement := /-- The denominator for the unweighted consecutive-product series is
    $a_n a_{n+1}\cdots a_{n+d-1}$. -/)
  (title := /-- Consecutive denominator -/)
  (latexEnv := "definition")]
noncomputable def consecutive_denominator (a : ℕ → ℕ) (d n : ℕ) : ℝ :=
  Finset.prod (Finset.range d) (fun j => (a (n + j) : ℝ))

@[blueprint "def:consecutive-series"
  (statement := /-- The unweighted consecutive-product series is
    $\sum_{n=1}^{\infty}1/(a_n a_{n+1}\cdots a_{n+d-1})$. -/)
  (title := /-- Consecutive-product series -/)
  (latexEnv := "definition")]
noncomputable def consecutive_series (a : ℕ → ℕ) (d : ℕ) : ℝ :=
  ∑' n : ℕ, (1 : ℝ) / consecutive_denominator a d (n + 1)

@[blueprint "def:growth-to-infinity-at-rate"
  (statement := /-- The sequence $a_n^{1/c^n}$ tends to $+\infty$. -/)
  (title := /-- Divergent normalized growth -/)
  (latexEnv := "definition")]
noncomputable def growth_to_infinity_at_rate (a : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    B ≤ Real.rpow (a n : ℝ) ((1 : ℝ) / c ^ n)

@[blueprint "def:frequently-large-at-rate"
  (statement := /-- The sequence $a_n^{1/c^n}$ has limsup $+\infty$, expressed as arbitrarily large values on every tail. -/)
  (title := /-- Frequently large normalized growth -/)
  (latexEnv := "definition")]
noncomputable def frequently_large_at_rate (a : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ B : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    B ≤ Real.rpow (a n : ℝ) ((1 : ℝ) / c ^ n)

@[blueprint "def:liminf-gt-one-at-rate"
  (statement := /-- The lower limit of $a_n^{1/c^n}$ is strictly greater than $1$. -/)
  (title := /-- Liminf growth above one -/)
  (latexEnv := "definition")]
noncomputable def liminf_gt_one_at_rate (a : ℕ → ℕ) (c : ℝ) : Prop :=
  ∃ K : ℝ, 1 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    K ≤ Real.rpow (a n : ℝ) ((1 : ℝ) / c ^ n)

@[blueprint "def:growth-limit-equals"
  (statement := /-- The normalized sequence $a_n^{1/c^n}$ converges to the real number $C$. -/)
  (title := /-- Normalized growth limit -/)
  (latexEnv := "definition")]
noncomputable def growth_limit_equals (a : ℕ → ℕ) (c C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |Real.rpow (a n : ℝ) ((1 : ℝ) / c ^ n) - C| < ε

@[blueprint "def:is-weight-maximum"
  (statement := /-- The natural number $W$ is the maximum of the finite weight list
    $w_0,\ldots,w_{d-1}$. -/)
  (title := /-- Maximum weight -/)
  (latexEnv := "definition")]
def is_weight_maximum (w : ℕ → ℕ) (d W : ℕ) : Prop :=
  (∀ j : ℕ, j < d → w j ≤ W) ∧ ∃ j : ℕ, j < d ∧ w j = W

@[blueprint "def:threshold-polynomial-value"
  (statement := /-- The threshold polynomial value is
    $P_{\mathbf w}(x)=(x-1)\sum_{j=0}^{d-1}w_jx^j-Wx^{d-1}$. -/)
  (title := /-- Threshold polynomial value -/)
  (latexEnv := "definition")]
noncomputable def threshold_polynomial_value (w : ℕ → ℕ) (d W : ℕ) (x : ℝ) : ℝ :=
  (x - 1) * (Finset.sum (Finset.range d) (fun j => (w j : ℝ) * x ^ j)) -
    (W : ℝ) * x ^ (d - 1)

@[blueprint "def:construction-polynomial-value"
  (statement := /-- The construction polynomial value is
    $\widetilde P_{\mathbf w}(x)=(x-1)\sum_{j=0}^{d-1}w_jx^j-x^{d-1}$. -/)
  (title := /-- Construction polynomial value -/)
  (latexEnv := "definition")]
noncomputable def construction_polynomial_value (w : ℕ → ℕ) (d : ℕ) (x : ℝ) : ℝ :=
  (x - 1) * (Finset.sum (Finset.range d) (fun j => (w j : ℝ) * x ^ j)) -
    x ^ (d - 1)

@[blueprint "def:is-positive-threshold-root"
  (statement := /-- A real number $c$ is the positive threshold root if $1<c$, $P_{\mathbf w}(c)=0$, and every positive root of $P_{\mathbf w}$ is equal to $c$. -/)
  (title := /-- Positive threshold root -/)
  (latexEnv := "definition")]
noncomputable def is_positive_threshold_root (w : ℕ → ℕ) (d W : ℕ) (c : ℝ) : Prop :=
  1 < c ∧ threshold_polynomial_value w d W c = 0 ∧
    ∀ x : ℝ, 0 < x → threshold_polynomial_value w d W x = 0 → x = c

@[blueprint "def:is-sharp-root"
  (statement := /-- A real number $\psi$ is the sharp unweighted root for length $d$ if $1<\psi$, $\psi^d=\psi^{d-1}+1$, and it is the unique positive solution of this equation. -/)
  (title := /-- Sharp unweighted root -/)
  (latexEnv := "definition")]
noncomputable def is_sharp_root (d : ℕ) (ψ : ℝ) : Prop :=
  1 < ψ ∧ ψ ^ d = ψ ^ (d - 1) + 1 ∧
    ∀ x : ℝ, 0 < x → x ^ d = x ^ (d - 1) + 1 → x = ψ

@[blueprint "def:is-largest-construction-root"
  (statement := /-- A real number $c$ is the largest positive construction root if it is a positive root of $\widetilde P_{\mathbf w}$ and every positive root is at most $c$. -/)
  (title := /-- Largest construction root -/)
  (latexEnv := "definition")]
noncomputable def is_largest_construction_root (w : ℕ → ℕ) (d : ℕ) (c : ℝ) : Prop :=
  0 < c ∧ construction_polynomial_value w d c = 0 ∧
    ∀ x : ℝ, 0 < x → construction_polynomial_value w d x = 0 → x ≤ c

@[blueprint "def:global-polynomial-bounds"
  (statement := /-- The coefficient sequence satisfies $b_n\le n^\eta$ and the weighted denominator satisfies
    $a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}}\ge n^{1+\tau}$ for all $n\ge 1$, with $0<\eta<\tau$. -/)
  (title := /-- Global polynomial bounds -/)
  (latexEnv := "definition")]
noncomputable def global_polynomial_bounds (a b w : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ η τ : ℝ, 0 < η ∧ η < τ ∧
    ∀ n : ℕ, 1 ≤ n →
      (b n : ℝ) ≤ Real.rpow (n : ℝ) η ∧
        Real.rpow (n : ℝ) (1 + τ) ≤ weighted_denominator a w d n

@[blueprint "def:eventual-polynomial-bounds"
  (statement := /-- The same polynomial bounds as in the theorem hold on a tail of the natural numbers. -/)
  (title := /-- Eventual polynomial bounds -/)
  (latexEnv := "definition")]
noncomputable def eventual_polynomial_bounds (a b w : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ η τ : ℝ, ∃ N0 : ℕ, 0 < η ∧ η < τ ∧ 1 ≤ N0 ∧
    ∀ n : ℕ, N0 ≤ n →
      (b n : ℝ) ≤ Real.rpow (n : ℝ) η ∧
        Real.rpow (n : ℝ) (1 + τ) ≤ weighted_denominator a w d n

@[blueprint "def:all-one-weights"
  (statement := /-- The unweighted case is encoded by the weight sequence $w_j=1$ for every index $j$. -/)
  (title := /-- All-one weights -/)
  (latexEnv := "definition")]
def all_one_weights (_d : ℕ) : ℕ → ℕ :=
  fun _ => 1

@[blueprint "def:admissible-interval-sequence"
  (statement := /-- A sequence $a$ is admissible between lower and upper integer scales $\beta$ and $\gamma$ if $\beta_n\le a_n\le\gamma_n$ for every $n$. -/)
  (title := /-- Admissible interval sequence -/)
  (latexEnv := "definition")]
def admissible_interval_sequence (β γ a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, β n ≤ a n ∧ a n ≤ γ n

@[blueprint "def:construction-endpoint-quantity"
  (statement := /-- The endpoint-comparison quantity is
    $\prod_{j=0}^{d-2}(\beta_{n+j}/\gamma_{n+j+1})^{w_j}
    (\beta_{n+d-1}/\beta_{n+d})^{w_{d-1}}\beta_{n+d-1}$. -/)
  (title := /-- Endpoint comparison quantity -/)
  (latexEnv := "definition")]
noncomputable def construction_endpoint_quantity (w β γ : ℕ → ℕ) (d n : ℕ) : ℝ :=
  (Finset.prod (Finset.range (d - 1))
      (fun j => (((β (n + j) : ℝ) / (γ (n + j + 1) : ℝ)) ^ (w j)))) *
    (((β (n + d - 1) : ℝ) / (β (n + d) : ℝ)) ^ (w (d - 1))) *
      (β (n + d - 1) : ℝ)

@[blueprint "def:construction-scales"
  (statement := /-- The lower and upper scales $\beta$ and $\gamma$ satisfy the hypotheses needed for the interval construction: positivity, monotonicity, $\beta_n\le\gamma_n$, summability at the lower scale, separation $\beta_n/\gamma_n\to0$, divergence of the endpoint-comparison quantity, preservation of the prescribed normalized growth for every admissible sequence, and eventual strict separation of adjacent scale intervals. -/)
  (title := /-- Construction scales -/)
  (latexEnv := "definition")]
noncomputable def construction_scales (w β γ : ℕ → ℕ) (d : ℕ) (c C : ℝ) : Prop :=
  positive_nat_sequence β ∧ positive_nat_sequence γ ∧ Monotone β ∧ Monotone γ ∧
    (∀ n : ℕ, β n ≤ γ n) ∧
    Summable (fun n : ℕ => (1 : ℝ) / weighted_denominator β w d (n + 1)) ∧
    (∀ R : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → R * (β n : ℝ) ≤ (γ n : ℝ)) ∧
    (∀ R : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      R ≤ construction_endpoint_quantity w β γ d n) ∧
    (∀ a : ℕ → ℕ, admissible_interval_sequence β γ a → growth_limit_equals a c C) ∧
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → γ n < β (n + 1))

@[blueprint "def:construction-interval-sums"
  (statement := /-- The set of all sums obtained by choosing an integer sequence $a_n$ with $\beta_n\le a_n\le\gamma_n$. -/)
  (title := /-- Construction interval sums -/)
  (latexEnv := "definition")]
noncomputable def construction_interval_sums (w : ℕ → ℕ) (d : ℕ) (β γ : ℕ → ℕ) : Set ℝ :=
  {x : ℝ | ∃ a : ℕ → ℕ, admissible_interval_sequence β γ a ∧
    x = weighted_series a (fun _ => 1) w d}

@[blueprint "lem:weighted-series-summable-of-eventual-bounds"
  (statement := /-- If the weighted denominator dominates $n^{1+\tau}$ on a tail and $b_n\le n^\eta$ there with $0<\eta<\tau$, then the weighted series is summable. -/)
  (proof := /-- The terms on the finite initial segment are irrelevant. On the remaining tail, the hypotheses give a comparison with the convergent $p$-series $n^{\eta-(1+\tau)}$, whose exponent is strictly less than $-1$ because $\eta<\tau$. -/)
  (title := /-- Summability from eventual polynomial bounds -/)
  (latexEnv := "lemma")]
lemma weighted_series_summable_of_eventual_bounds (a b w : ℕ → ℕ) (d : ℕ)
    (hbounds : eventual_polynomial_bounds a b w d) :
    Summable (fun n : ℕ => (b (n + 1) : ℝ) / weighted_denominator a w d (n + 1)) := by sorry

@[blueprint "lem:mahler-criterion"
  (statement := /-- Let $z_n$ be nonnegative rational terms with real sum $S\in\mathbb Q$. Suppose positive integers $D_N$ clear the denominators of the partial sums and all tails are positive. Then the scaled tails $D_N(S-\sum_{n\le N}z_n)$ are bounded below by a positive constant. -/)
  (proof := /-- Write $S=p/q$ with $p,q\in\mathbb Z$ and $q>0$. For each $N$, the cleared partial sum hypothesis implies that $D_N(S-\sum_{n\le N}z_n)$ is a positive rational number whose denominator divides $q$. Hence it is at least $1/q$, uniformly in $N$. -/)
  (title := /-- Mahler irrationality criterion -/)
  (latexEnv := "lemma")]
lemma mahler_criterion (z : ℕ → ℚ) (D : ℕ → ℕ) (S : ℚ)
    (hDpos : ∀ N : ℕ, 0 < D N)
    (hsum : HasSum (fun n : ℕ => (z n : ℝ)) (S : ℝ))
    (hpartial : ∀ N : ℕ, ∃ m : ℤ,
      (D N : ℚ) * (Finset.sum (Finset.range (N + 1)) (fun n => z n)) = (m : ℚ))
    (htailpos : ∀ N : ℕ,
      0 < (S : ℝ) - Finset.sum (Finset.range (N + 1)) (fun n => (z n : ℝ))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ,
      ε ≤ (D N : ℝ) *
        ((S : ℝ) - Finset.sum (Finset.range (N + 1)) (fun n => (z n : ℝ))) := by sorry

@[blueprint "lem:borel-peak-indices"
  (statement := /-- If $\delta_n>0$ is summable and $\mu_n$ is a positive sequence that is arbitrarily large on every tail, then for every starting index there is an index $m$ such that $\mu_{m+1}>(1+\delta_m)\mu_k$ for all $k\le m$. -/)
  (proof := /-- If only finitely many such indices existed, then from the last failure onward each new value would be bounded by multiplying the previous running maximum by $1+\delta_n$. Since $\sum\delta_n$ converges, the infinite product $\prod(1+\delta_n)$ is finite, and this would bound the whole tail of $\mu_n$, contradicting the tail-unboundedness hypothesis. -/)
  (title := /-- Borel peak indices -/)
  (latexEnv := "lemma")]
lemma borel_peak_indices (δ μ : ℕ → ℝ)
    (hδpos : ∀ n : ℕ, 0 < δ n)
    (hδsum : Summable δ)
    (hμpos : ∀ n : ℕ, 0 < μ n)
    (hμunbounded : ∀ B : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ B ≤ μ n) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k : ℕ, k ≤ m → μ (m + 1) > (1 + δ m) * μ k := by sorry

@[blueprint "lem:weighted-tail-estimate"
  (statement := /-- Let $x_k$ be nondecreasing and let $0\le y_k\le k^\eta$. If $x_k\ge k^{1+\tau}$ on an interval with $\eta<\tau$, then the interval sum of $y_k/x_k$ is bounded by a constant times $x_Q^{-(\tau-\eta)/(1+\tau)}$. If instead $x_k\ge e^k$, the interval sum is bounded by a constant times $(\log x_Q)^{1+\eta}/x_Q$. -/)
  (proof := /-- Partition the interval into dyadic blocks according to the size of $x_k$ relative to $x_Q$. In the polynomial case, the lower bound $x_k\ge k^{1+\tau}$ controls both the number of indices in each block and the size of $y_k$ on that block, producing a convergent geometric series because $\tau>\eta$. In the exponential case, $x_k\ge e^k$ gives $k\ll j+\log x_Q$ on the $j$th dyadic block, and summing $(j+\log x_Q)^{1+\eta}/2^j$ gives the asserted logarithmic factor. -/)
  (title := /-- Weighted dyadic tail estimate -/)
  (latexEnv := "lemma")]
lemma weighted_tail_estimate (x y : ℕ → ℝ) (η τ : ℝ)
    (hη : 0 ≤ η) (hτ : η < τ)
    (hxmono : Monotone x)
    (hy : ∀ k : ℕ, 0 ≤ y k ∧ y k ≤ Real.rpow (k : ℝ) η) :
    (∃ Cpoly : ℝ, 0 < Cpoly ∧ ∀ Q R : ℕ, 1 ≤ Q → Q ≤ R →
      (∀ k : ℕ, Q ≤ k → k ≤ R → Real.rpow (k : ℝ) (1 + τ) ≤ x k) →
        Finset.sum (Finset.Icc Q R) (fun k => y k / x k) ≤
          Cpoly * Real.rpow (x Q) (-((τ - η) / (1 + τ)))) ∧
    (∃ Cexp : ℝ, 0 < Cexp ∧ ∀ Q R : ℕ, 1 ≤ Q → Q ≤ R →
      (∀ k : ℕ, Q ≤ k → k ≤ R → Real.exp (k : ℝ) ≤ x k) →
        Finset.sum (Finset.Icc Q R) (fun k => y k / x k) ≤
          Cexp * (Real.rpow (Real.log (x Q)) (1 + η) / x Q)) := by sorry

@[blueprint "lem:local-peak-bound"
  (statement := /-- Suppose $Q\ge P+d-2$ and $\mu_{Q+1}>(1+Q^{-2})\mu_k$ for every $P\le k\le Q$. With $\mu_n=\log a_n/c^n$ and $c$ the threshold root, the product $(a_P\cdots a_Q)^W/x_{Q+1}$ is at most $a_{Q+1}^{-1/(Q^2+1)}$. -/)
  (proof := /-- The root identity $Wc^{d-1}=(c-1)\sum_{j=0}^{d-1}w_jc^j$ rewrites the weighted exponent in $x_{Q+1}$. The local peak inequality replaces every earlier $\mu_k$ by $\mu_{Q+1}/(1+Q^{-2})$, leaving a negative remainder of size at least $c^{Q+1}\mu_{Q+1}/(Q^2+1)$. Exponentiating gives the stated power of $a_{Q+1}$. -/)
  (title := /-- Local peak bound -/)
  (latexEnv := "lemma")]
lemma local_peak_bound (a w : ℕ → ℕ) (d W P Q : ℕ) (c : ℝ) (μ : ℕ → ℝ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hW : is_weight_maximum w d W)
    (hc : is_positive_threshold_root w d W c)
    (hμ : ∀ n : ℕ, μ n = Real.log (a n : ℝ) / c ^ n)
    (hPQ : P + d - 2 ≤ Q)
    (hpeak : ∀ k : ℕ, P ≤ k → k ≤ Q →
      μ (Q + 1) > (1 + (1 : ℝ) / (Q : ℝ) ^ 2) * μ k) :
    (Finset.prod (Finset.Icc P Q) (fun k => ((a k : ℝ) ^ W))) /
        weighted_denominator a w d (Q + 1) ≤
      Real.rpow (a (Q + 1) : ℝ) (-(1 / ((Q : ℝ) ^ 2 + 1))) := by sorry

@[blueprint "lem:tail-product-liminf-zero"
  (statement := /-- Under the hypotheses of the general theorem with eventual polynomial bounds, the products $D_N$ times the corresponding tails have lower limit zero. -/)
  (proof := /-- Apply \cref{lem:borel-peak-indices} to $\mu_n=\log a_n/c^n$ and $\delta_n=n^{-2}$. If $x_{N+1}$ is infinitely often at least a fixed power of $D_N$, the polynomial part of \cref{lem:weighted-tail-estimate} gives the result. If $a_n\ge e^n$ on the relevant tail, combine the exponential part of \cref{lem:weighted-tail-estimate} with \cref{lem:local-peak-bound}. In the remaining case, choose the last index before a long exponential-growth block, then the first local peak inside it; the same local-peak estimate controls the initial part of the tail, while the polynomial estimate controls the part beyond the large peak. These three cases exhaust all possibilities and produce arbitrarily small values of $D_Nr_N$. -/)
  (title := /-- Vanishing scaled tails -/)
  (latexEnv := "lemma")]
lemma tail_product_liminf_zero (a b w : ℕ → ℕ) (d W : ℕ) (c : ℝ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hW : is_weight_maximum w d W)
    (hc : is_positive_threshold_root w d W c)
    (ha : positive_nat_sequence a)
    (hb : positive_nat_sequence b)
    (hmono : Monotone a)
    (hbounds : eventual_polynomial_bounds a b w d)
    (hgrowth : frequently_large_at_rate a c) :
    ∀ ε : ℝ, 0 < ε → ∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧
      (Finset.prod (Finset.range (N + 1)) (fun k => ((a k : ℝ) ^ W))) *
          (∑' m : ℕ, (b (N + 1 + m) : ℝ) /
            weighted_denominator a w d (N + 1 + m)) < ε := by
  sorry_using [borel_peak_indices, weighted_tail_estimate, local_peak_bound]

@[blueprint "lem:general-irrationality-from-tail-liminf"
  (statement := /-- If the scaled tails supplied by the preceding proposition have lower limit zero, then the weighted series is irrational. -/)
  (proof := /-- By \cref{lem:weighted-series-summable-of-eventual-bounds}, the weighted series is convergent. If its sum were rational, then the denominators $D_N=\prod_{k\le N}a_k^W$ would clear every finite partial sum, and \cref{lem:mahler-criterion} would give a positive lower bound for all scaled tails. This contradicts \cref{lem:tail-product-liminf-zero}. -/)
  (title := /-- Irrationality from vanishing scaled tails -/)
  (latexEnv := "lemma")]
lemma general_irrationality_from_tail_liminf (a b w : ℕ → ℕ) (d W : ℕ) (c : ℝ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hW : is_weight_maximum w d W)
    (hc : is_positive_threshold_root w d W c)
    (ha : positive_nat_sequence a)
    (hb : positive_nat_sequence b)
    (hmono : Monotone a)
    (hbounds : eventual_polynomial_bounds a b w d)
    (hgrowth : frequently_large_at_rate a c) :
    Irrational (weighted_series a b w d) := by
  sorry_using [weighted_series_summable_of_eventual_bounds, mahler_criterion, tail_product_liminf_zero]

@[blueprint "lem:global-bounds-imply-eventual-bounds"
  (statement := /-- Bounds that hold for every $n\ge1$ also hold on a tail. -/)
  (proof := /-- Take the initial tail index to be $1$ and keep the same exponents $\eta$ and $\tau$. -/)
  (title := /-- Global bounds imply eventual bounds -/)
  (latexEnv := "lemma")]
lemma global_bounds_imply_eventual_bounds (a b w : ℕ → ℕ) (d : ℕ)
    (hbounds : global_polynomial_bounds a b w d) :
    eventual_polynomial_bounds a b w d := by sorry

@[blueprint "thm:erdos1051-general"
  (statement := /-- Fix $d\ge1$ and nonnegative weights $w_0,\ldots,w_{d-1}$ with $w_{d-1}\ge1$. Let $W=\max_j w_j$, and let $c$ be the unique positive root of $P_{\mathbf w}(x)=(x-1)\sum_{j=0}^{d-1}w_jx^j-Wx^{d-1}$. If $a_n$ and $b_n$ are positive integer sequences, $a_n$ is nondecreasing, the polynomial bounds $b_n\le n^\eta$ and $a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}}\ge n^{1+\tau}$ hold for some $0<\eta<\tau$, and $a_n^{1/c^n}$ is arbitrarily large on every tail, then the weighted series is irrational. -/)
  (proof := /-- The global polynomial hypotheses imply the eventual bounds by \cref{lem:global-bounds-imply-eventual-bounds}. The irrationality statement is then exactly \cref{lem:general-irrationality-from-tail-liminf}. -/)
  (title := /-- General Erdos--Graham irrationality theorem -/)
  (latexEnv := "theorem")]
theorem erdos1051_general (a b w : ℕ → ℕ) (d W : ℕ) (c : ℝ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hW : is_weight_maximum w d W)
    (hc : is_positive_threshold_root w d W c)
    (ha : positive_nat_sequence a)
    (hb : positive_nat_sequence b)
    (hmono : Monotone a)
    (hbounds : global_polynomial_bounds a b w d)
    (hgrowth : frequently_large_at_rate a c) :
    Irrational (weighted_series a b w d) := by
  sorry_using [global_bounds_imply_eventual_bounds, general_irrationality_from_tail_liminf]

@[blueprint "lem:all-one-weight-maximum"
  (statement := /-- In the all-one weight vector of positive length, the maximum weight is $1$. -/)
  (proof := /-- Every displayed weight is definitionally equal to $1$, and since $d>0$ the index $0$ witnesses that this value is attained. -/)
  (title := /-- Maximum of all-one weights -/)
  (latexEnv := "lemma")]
lemma all_one_weight_maximum (d : ℕ) (hd : 0 < d) :
    is_weight_maximum (all_one_weights d) d 1 := by sorry

@[blueprint "lem:all-one-threshold-root-matches-sharp-root"
  (statement := /-- For the all-one weight vector, the threshold polynomial is $x^d-x^{d-1}-1$, so the positive threshold root is precisely the sharp root $\psi$ satisfying $\psi^d=\psi^{d-1}+1$. -/)
  (proof := /-- The finite geometric identity $(x-1)\sum_{j=0}^{d-1}x^j=x^d-1$ rewrites the all-one threshold polynomial as $x^d-x^{d-1}-1$. The defining equation and uniqueness clause in the sharp-root hypothesis therefore give the threshold-root predicate. -/)
  (title := /-- All-one threshold root -/)
  (latexEnv := "lemma")]
lemma all_one_threshold_root_matches_sharp_root (d : ℕ) (ψ : ℝ)
    (hd : 0 < d) (hψ : is_sharp_root d ψ) :
    is_positive_threshold_root (all_one_weights d) d 1 ψ := by sorry

@[blueprint "lem:growth-to-infinity-implies-frequently-large"
  (statement := /-- If $a_n^{1/c^n}\to+\infty$, then the same normalized sequence is arbitrarily large on every tail. -/)
  (proof := /-- Given a threshold and a starting index, apply convergence to $+\infty$ to the same threshold and then choose any index beyond both the convergence index and the prescribed starting index. -/)
  (title := /-- Divergence implies frequent largeness -/)
  (latexEnv := "lemma")]
lemma growth_to_infinity_implies_frequently_large (a : ℕ → ℕ) (c : ℝ)
    (hgrowth : growth_to_infinity_at_rate a c) :
    frequently_large_at_rate a c := by sorry

@[blueprint "lem:all-one-eventual-bounds-from-sharp-growth"
  (statement := /-- For the unweighted consecutive-product series, positive nondecreasing integer terms and the condition $a_n^{1/\psi^n}\to+\infty$ imply the eventual polynomial bounds needed by the general argument. -/)
  (proof := /-- Since the normalized growth tends to infinity, the terms $a_n$ eventually dominate every fixed polynomial in $n$. Multiplying $d$ consecutive positive nondecreasing terms preserves such a tail lower bound for the denominator, while the coefficient sequence is identically $1$ and therefore satisfies $1\le n^\eta$ for any fixed positive $\eta$ on the same tail. -/)
  (title := /-- Eventual bounds in the all-one case -/)
  (latexEnv := "lemma")]
lemma all_one_eventual_bounds_from_sharp_growth (a : ℕ → ℕ) (d : ℕ) (ψ : ℝ)
    (hd : 0 < d)
    (hψ : is_sharp_root d ψ)
    (ha : positive_nat_sequence a)
    (hmono : Monotone a)
    (hgrowth : growth_to_infinity_at_rate a ψ) :
    eventual_polynomial_bounds a (fun _ => 1) (all_one_weights d) d := by sorry

@[blueprint "lem:consecutive-series-equals-weighted-all-one"
  (statement := /-- The consecutive-product series is the weighted series with $b_n=1$ and all weights equal to $1$. -/)
  (proof := /-- With $w_j=1$, each factor $a_{n+j}^{w_j}$ is $a_{n+j}$, and the shifted `tsum` definitions of the two series coincide term by term. -/)
  (title := /-- Consecutive series as all-one weighted series -/)
  (latexEnv := "lemma")]
lemma consecutive_series_equals_weighted_all_one (a : ℕ → ℕ) (d : ℕ) :
    consecutive_series a d = weighted_series a (fun _ => 1) (all_one_weights d) d := by sorry

@[blueprint "lem:sharp-positive-specialization"
  (statement := /-- Let $d\ge1$ and let $\psi$ be the sharp root. If $a_n$ is a positive nondecreasing integer sequence and $a_n^{1/\psi^n}\to+\infty$, then $\sum_{n=1}^{\infty}1/(a_n\cdots a_{n+d-1})$ is irrational. -/)
  (proof := /-- The all-one weight vector has maximum $1$ by \cref{lem:all-one-weight-maximum}, and its threshold root is $\psi$ by \cref{lem:all-one-threshold-root-matches-sharp-root}. The growth hypothesis gives frequent largeness by \cref{lem:growth-to-infinity-implies-frequently-large}, and it gives the needed eventual denominator bounds by \cref{lem:all-one-eventual-bounds-from-sharp-growth}. Applying \cref{lem:general-irrationality-from-tail-liminf} to the all-one weighted series and then using \cref{lem:consecutive-series-equals-weighted-all-one} gives the claimed consecutive-product statement. -/)
  (title := /-- Positive sharp specialization -/)
  (latexEnv := "lemma")]
lemma sharp_positive_specialization (a : ℕ → ℕ) (d : ℕ) (ψ : ℝ)
    (hd : 0 < d)
    (hψ : is_sharp_root d ψ)
    (ha : positive_nat_sequence a)
    (hmono : Monotone a)
    (hgrowth : growth_to_infinity_at_rate a ψ) :
    Irrational (consecutive_series a d) := by
  sorry_using [all_one_weight_maximum, all_one_threshold_root_matches_sharp_root,
    growth_to_infinity_implies_frequently_large, all_one_eventual_bounds_from_sharp_growth,
    general_irrationality_from_tail_liminf, consecutive_series_equals_weighted_all_one]

@[blueprint "lem:interval-construction-ranges"
  (statement := /-- Under the construction-scale hypotheses, the set of all sums obtained by choices $\beta_n\le a_n\le\gamma_n$ is a finite union of nondegenerate closed bounded intervals. -/)
  (proof := /-- For sufficiently large $N$, the endpoint-comparison condition ensures that adjacent intervals obtained by varying $a_{N+1}$ overlap. Inductively, every interval determined after $N$ choices is exactly the union of its refinements after $N+1$ choices. Since the tails have lengths tending to zero by the summability hypothesis, the full set of sums is the finite union of the closed intervals obtained after one fixed large stage, and the endpoint separation makes these intervals nondegenerate. -/)
  (title := /-- Interval range of the construction -/)
  (latexEnv := "lemma")]
lemma interval_construction_ranges (w β γ : ℕ → ℕ) (d : ℕ) (c C : ℝ)
    (hscales : construction_scales w β γ d c C) :
    ∃ intervals : Finset (ℝ × ℝ),
      (∃ I : ℝ × ℝ, I ∈ intervals ∧ I.1 < I.2) ∧
        ∀ x : ℝ, x ∈ construction_interval_sums w d β γ ↔
          ∃ I : ℝ × ℝ, I ∈ intervals ∧ I.1 ≤ x ∧ x ≤ I.2 := by sorry

@[blueprint "lem:finite-interval-union-contains-rational"
  (statement := /-- Every finite union of real closed intervals that contains a nondegenerate interval contains a rational number. -/)
  (proof := /-- Choose one interval with endpoints $u<v$. The density of the rationals supplies $q\in\mathbb Q$ with $u<q<v$, and hence $q$ belongs to that closed interval and to the finite union. -/)
  (title := /-- Rational point in a finite interval union -/)
  (latexEnv := "lemma")]
lemma finite_interval_union_contains_rational (intervals : Finset (ℝ × ℝ))
    (hnondegenerate : ∃ I : ℝ × ℝ, I ∈ intervals ∧ I.1 < I.2) :
    ∃ q : ℚ, ∃ I : ℝ × ℝ, I ∈ intervals ∧ I.1 ≤ (q : ℝ) ∧ (q : ℝ) ≤ I.2 := by sorry

@[blueprint "lem:finite-prefix-modification-preserves-counterexample"
  (statement := /-- If a sequence has the prescribed normalized growth, rational weighted sum, and is eventually strictly increasing, then changing finitely many initial terms can make it strictly increasing while preserving the same normalized growth limit and rationality of the weighted sum. -/)
  (proof := /-- The normalized growth limit is unchanged by altering finitely many terms. The difference between the old weighted series and the new one is a finite sum of rational numbers, so rationality is preserved. Since the original sequence is eventually strictly increasing and the scale gaps are eventually large, the finite initial block can be chosen as a strictly increasing block ending below the first untouched term. -/)
  (title := /-- Finite-prefix modification -/)
  (latexEnv := "lemma")]
lemma finite_prefix_modification_preserves_counterexample (a w : ℕ → ℕ) (d : ℕ) (c C : ℝ)
    (hgrowth : growth_limit_equals a c C)
    (hrat : ∃ q : ℚ, weighted_series a (fun _ => 1) w d = (q : ℝ))
    (heventual : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a n < a (n + 1)) :
    ∃ a' : ℕ → ℕ, strictly_increasing_positive_integer_sequence a' ∧
      growth_limit_equals a' c C ∧
        ∃ q : ℚ, weighted_series a' (fun _ => 1) w d = (q : ℝ) := by sorry

@[blueprint "lem:rational-sum-sequence-from-scales"
  (statement := /-- Construction scales yield a strictly increasing positive integer sequence with the prescribed normalized growth and rational weighted sum. -/)
  (proof := /-- By \cref{lem:interval-construction-ranges}, the set of admissible sums is a finite union of nondegenerate closed intervals. By \cref{lem:finite-interval-union-contains-rational}, one of these sums is rational, so an admissible sequence realizes a rational weighted sum. The scale hypotheses give the prescribed growth limit and eventual strict increase, and \cref{lem:finite-prefix-modification-preserves-counterexample} turns this into a globally strictly increasing positive sequence without changing the growth limit or rationality. -/)
  (title := /-- Rational sequence from scales -/)
  (latexEnv := "lemma")]
lemma rational_sum_sequence_from_scales (w β γ : ℕ → ℕ) (d : ℕ) (c C : ℝ)
    (hscales : construction_scales w β γ d c C) :
    ∃ a : ℕ → ℕ, strictly_increasing_positive_integer_sequence a ∧
      growth_limit_equals a c C ∧
        ∃ q : ℚ, weighted_series a (fun _ => 1) w d = (q : ℝ) := by
  sorry_using [interval_construction_ranges, finite_interval_union_contains_rational,
    finite_prefix_modification_preserves_counterexample]

@[blueprint "lem:construction-scales-exist"
  (statement := /-- Let $c$ be the largest positive root of $\widetilde P_{\mathbf w}$. For every $C>1$, the choices $\beta_n=\lfloor C^{c^n+n^2+1}\rfloor$ and $\gamma_n=\lfloor C^{c^n+n^2+n}\rfloor$ satisfy the construction-scale hypotheses. -/)
  (proof := /-- The displayed definitions are positive and increasing, and $\beta_n\le\gamma_n$. Their ratio tends to zero because the exponent gap is linear in $n$. The summability condition follows from the double-exponential lower scale. The endpoint quantity has logarithm $n^2+O(n)$ after the defining root equation for $c$ cancels the terms of order $c^n$, so it tends to $+\infty$. Every admissible sequence is squeezed between $\beta$ and $\gamma$, hence has normalized growth limit $C$. Finally, the double-exponential gaps imply $\gamma_n<\beta_{n+1}$ for all sufficiently large $n$. -/)
  (title := /-- Existence of construction scales -/)
  (latexEnv := "lemma")]
lemma construction_scales_exist (w : ℕ → ℕ) (d : ℕ) (c C : ℝ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hc : is_largest_construction_root w d c)
    (hC : 1 < C) :
    ∃ β γ : ℕ → ℕ, construction_scales w β γ d c C := by sorry

@[blueprint "lem:erdos1051-construction-counterexample"
  (statement := /-- For the largest positive construction root $c$ and every $C>1$, there is a strictly increasing positive integer sequence with normalized growth limit $C$ whose weighted sum with coefficients $1$ is rational. -/)
  (proof := /-- The scales required for the construction exist by \cref{lem:construction-scales-exist}. Applying \cref{lem:rational-sum-sequence-from-scales} to those scales gives the desired sequence and rational sum. -/)
  (title := /-- General rational counterexample construction -/)
  (latexEnv := "lemma")]
lemma erdos1051_construction_counterexample (w : ℕ → ℕ) (d : ℕ) (c C : ℝ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hc : is_largest_construction_root w d c)
    (hC : 1 < C) :
    ∃ a : ℕ → ℕ, strictly_increasing_positive_integer_sequence a ∧
      growth_limit_equals a c C ∧
        ∃ q : ℚ, weighted_series a (fun _ => 1) w d = (q : ℝ) := by
  sorry_using [construction_scales_exist, rational_sum_sequence_from_scales]

@[blueprint "lem:all-one-construction-root-matches-sharp-root"
  (statement := /-- In the all-one case, the construction polynomial is also $x^d-x^{d-1}-1$, so the sharp root $\psi$ is the largest positive construction root. -/)
  (proof := /-- The all-one construction polynomial simplifies to the same equation $x^d=x^{d-1}+1$. The uniqueness clause in the sharp-root hypothesis implies that every positive root equals $\psi$, and therefore every positive root is at most $\psi$. -/)
  (title := /-- All-one construction root -/)
  (latexEnv := "lemma")]
lemma all_one_construction_root_matches_sharp_root (d : ℕ) (ψ : ℝ)
    (hd : 0 < d) (hψ : is_sharp_root d ψ) :
    is_largest_construction_root (all_one_weights d) d ψ := by sorry

@[blueprint "lem:sharp-negative-specialization"
  (statement := /-- For every $C>1$, there is a strictly increasing positive integer sequence with $a_n^{1/\psi^n}\to C$ for which the unweighted consecutive-product sum is rational. -/)
  (proof := /-- The sharp root is the largest construction root for all-one weights by \cref{lem:all-one-construction-root-matches-sharp-root}. The general construction \cref{lem:erdos1051-construction-counterexample} therefore gives a strictly increasing sequence with rational all-one weighted sum and normalized growth limit $C$. Finally \cref{lem:consecutive-series-equals-weighted-all-one} identifies that weighted sum with the consecutive-product series. -/)
  (title := /-- Negative sharp specialization -/)
  (latexEnv := "lemma")]
lemma sharp_negative_specialization (d : ℕ) (ψ C : ℝ)
    (hd : 0 < d)
    (hψ : is_sharp_root d ψ)
    (hC : 1 < C) :
    ∃ a : ℕ → ℕ, strictly_increasing_positive_integer_sequence a ∧
      growth_limit_equals a ψ C ∧
        ∃ q : ℚ, consecutive_series a d = (q : ℝ) := by
  sorry_using [all_one_construction_root_matches_sharp_root,
    erdos1051_construction_counterexample, consecutive_series_equals_weighted_all_one]

@[blueprint "thm:erdos1051-sharp"
  (statement := /-- Fix $d\ge1$ and let $\psi>1$ be the unique positive solution of $\psi^d=\psi^{d-1}+1$. First, every positive nondecreasing integer sequence with $a_n^{1/\psi^n}\to+\infty$ has irrational consecutive-product sum. Second, for every $C>1$ there is a strictly increasing positive integer sequence with $a_n^{1/\psi^n}\to C$ whose consecutive-product sum is rational. -/)
  (proof := /-- The irrationality assertion is \cref{lem:sharp-positive-specialization}. The rational counterexample assertion is \cref{lem:sharp-negative-specialization}. -/)
  (title := /-- Sharp unweighted Erdos--Graham theorem -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp (d : ℕ) (ψ : ℝ)
    (hd : 0 < d)
    (hψ : is_sharp_root d ψ) :
    (∀ a : ℕ → ℕ, positive_nat_sequence a → Monotone a →
      growth_to_infinity_at_rate a ψ → Irrational (consecutive_series a d)) ∧
    (∀ C : ℝ, 1 < C → ∃ a : ℕ → ℕ,
      strictly_increasing_positive_integer_sequence a ∧ growth_limit_equals a ψ C ∧
        ∃ q : ℚ, consecutive_series a d = (q : ℝ)) := by
  sorry_using [sharp_positive_specialization, sharp_negative_specialization]

@[blueprint "lem:sharp-root-two-exists"
  (statement := /-- There exists a sharp root for $d=2$; equivalently, the equation $x^2=x+1$ has a unique positive solution greater than $1$. -/)
  (proof := /-- The positive solution is the golden ratio $(1+\sqrt5)/2$. Direct algebra verifies the equation, and the quadratic has no other positive solution. -/)
  (title := /-- Existence of the sharp root for two terms -/)
  (latexEnv := "lemma")]
lemma sharp_root_two_exists : ∃ ψ : ℝ, is_sharp_root 2 ψ := by sorry

@[blueprint "lem:sharp-root-two-lt-two"
  (statement := /-- The sharp root for $d=2$ is less than $2$. -/)
  (proof := /-- The unique positive root is $(1+\sqrt5)/2$, and $\sqrt5<3$, so this root is less than $2$. -/)
  (title := /-- The two-term sharp root is below two -/)
  (latexEnv := "lemma")]
lemma sharp_root_two_lt_two (ψ : ℝ) (hψ : is_sharp_root 2 ψ) : ψ < 2 := by sorry

@[blueprint "lem:liminf-base-two-to-growth-sharp-two"
  (statement := /-- If $\liminf a_n^{1/2^n}>1$ and $\psi$ is the sharp two-term root, then $a_n^{1/\psi^n}\to+\infty$. -/)
  (proof := /-- By \cref{lem:sharp-root-two-lt-two}, one has $\psi<2$. A uniform lower bound $a_n^{1/2^n}\ge K>1$ on a tail implies $a_n^{1/\psi^n}\ge K^{(2/\psi)^n}$ on the same tail, and the latter tends to $+\infty$. -/)
  (title := /-- Base-two liminf implies sharp growth -/)
  (latexEnv := "lemma")]
lemma liminf_base_two_to_growth_sharp_two (a : ℕ → ℕ) (ψ : ℝ)
    (hψ : is_sharp_root 2 ψ)
    (hgrowth : liminf_gt_one_at_rate a 2) :
    growth_to_infinity_at_rate a ψ := by
  sorry_using [sharp_root_two_lt_two]

@[blueprint "lem:strict-mono-sequence-monotone"
  (statement := /-- Every strictly increasing sequence is nondecreasing. -/)
  (proof := /-- If $m\le n$, then either $m=n$ or $m<n$; in the second case strict monotonicity gives $a_m<a_n$, and in both cases $a_m\le a_n$. -/)
  (title := /-- Strict monotonicity implies monotonicity -/)
  (latexEnv := "lemma")]
lemma strict_mono_sequence_monotone (a : ℕ → ℕ) (hstrict : StrictMono a) :
    Monotone a := by sorry

@[blueprint "thm:erdos-graham-positive-answer"
  (statement := /-- If $a_1<a_2<\cdots$ is a sequence of positive integers and $\liminf_{n\to\infty}a_n^{1/2^n}>1$, then $\sum_{n=1}^{\infty}1/(a_na_{n+1})$ is irrational. -/)
  (proof := /-- Choose the sharp two-term root using \cref{lem:sharp-root-two-exists}. The growth hypothesis implies growth to infinity at this sharper rate by \cref{lem:liminf-base-two-to-growth-sharp-two}. Strict monotonicity gives the nondecreasing hypothesis by \cref{lem:strict-mono-sequence-monotone}. The positive part of \cref{thm:erdos1051-sharp} with $d=2$ then gives the irrationality of the two-term consecutive-product series. -/)
  (title := /-- Positive answer to the Erdos--Graham question -/)
  (latexEnv := "theorem")]
theorem erdos_graham_positive_answer (a : ℕ → ℕ)
    (ha : positive_nat_sequence a)
    (hstrict : StrictMono a)
    (hgrowth : liminf_gt_one_at_rate a 2) :
    Irrational (consecutive_series a 2) := by
  sorry_using [sharp_root_two_exists, liminf_base_two_to_growth_sharp_two,
    strict_mono_sequence_monotone, erdos1051_sharp]
