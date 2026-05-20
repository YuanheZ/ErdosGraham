import Mathlib
import Architect

set_option linter.all false
set_option maxHeartbeats 500000

open scoped BigOperators Topology
open Filter

noncomputable section

@[blueprint "def:positive-nat-seq"
  (statement := /-- A sequence of natural numbers is a positive-integer sequence when every term is positive. -/)
  (title := /-- Positive integer sequences -/)
  (latexEnv := "definition")]
def positive_nat_seq (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < a n

@[blueprint "def:liminf-greater-than-one-at-base"
  (statement := /-- For a positive real base $B$, the shifted sequence $a_n^{1/B^n}$ has lower limit greater than $1$ if it is eventually bounded below by some real number strictly larger than $1$. -/)
  (title := /-- Lower limit above one -/)
  (latexEnv := "definition")]
def liminf_greater_than_one_at_base (a : ℕ → ℕ) (base : ℝ) : Prop :=
  ∃ θ : ℝ, 1 < θ ∧
    Filter.Eventually (fun n : ℕ => θ ≤ ((a n : ℝ) ^ ((1 : ℝ) / (base ^ n)))) atTop

@[blueprint "def:tends-to-infinity-at-root"
  (statement := /-- The sequence $a_n$ grows infinitely fast at the root scale $c$ when $a_n^{1/c^n}$ tends to $+
\infty$. -/)
  (title := /-- Infinite root-scale growth -/)
  (latexEnv := "definition")]
def tends_to_infinity_at_root (a : ℕ → ℕ) (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => ((a n : ℝ) ^ ((1 : ℝ) / (c ^ n)))) atTop atTop

@[blueprint "def:tends-to-finite-at-root"
  (statement := /-- The sequence $a_n$ has finite root-scale limit $C$ at the scale $c$ when $a_n^{1/c^n}$ tends to $C$. -/)
  (title := /-- Finite root-scale growth -/)
  (latexEnv := "definition")]
def tends_to_finite_at_root (a : ℕ → ℕ) (c C : ℝ) : Prop :=
  Tendsto (fun n : ℕ => ((a n : ℝ) ^ ((1 : ℝ) / (c ^ n)))) atTop (𝓝 C)

@[blueprint "def:limsup-infinite-at-root"
  (statement := /-- The root-scale limsup of $a_n$ at scale $c$ is infinite when the quantities $a_n^{1/c^n}$ exceed every real bound arbitrarily far out. -/)
  (title := /-- Infinite root-scale limsup -/)
  (latexEnv := "definition")]
def limsup_infinite_at_root (a : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ M : ℝ, Filter.Frequently (fun n : ℕ => M ≤ ((a n : ℝ) ^ ((1 : ℝ) / (c ^ n)))) atTop

@[blueprint "def:has-zero-liminf-at-top"
  (statement := /-- A real sequence has limit inferior zero along $\mathbb N$ if it falls below every positive real number arbitrarily far out. -/)
  (title := /-- Zero limit inferior -/)
  (latexEnv := "definition")]
def has_zero_liminf_at_top (u : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Filter.Frequently (fun n : ℕ => u n < ε) atTop

@[blueprint "def:unit-weights"
  (statement := /-- The all-ones weight vector is represented as the constant sequence $w_j=1$. -/)
  (title := /-- Unit weights -/)
  (latexEnv := "definition")]
def unit_weights : ℕ → ℕ :=
  fun _ => 1

@[blueprint "def:weighted-window-product"
  (statement := /-- For weights $w_0,\ldots,w_{d-1}$ and a sequence $a_n$, the shifted weighted window product is $\prod_{j=0}^{d-1} a_{n+j}^{w_j}$. -/)
  (title := /-- Weighted window products -/)
  (latexEnv := "definition")]
def weighted_window_product (d : ℕ) (w a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.range d, (a (n + j)) ^ (w j)

@[blueprint "def:length-product-term"
  (statement := /-- The $n$th reciprocal product term of length $d$ is $1/(a_n a_{n+1}\cdots a_{n+d-1})$, with the paper's indexing shifted to start at $0$. -/)
  (title := /-- Length-product summands -/)
  (latexEnv := "definition")]
def length_product_term (d : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (1 : ℝ) / ((∏ j ∈ Finset.range d, a (n + j)) : ℝ)

@[blueprint "def:length-product-series"
  (statement := /-- The shifted length-$d$ reciprocal product series is $\sum_{n\ge 0}1/(a_n\cdots a_{n+d-1})$. -/)
  (title := /-- Length-product series -/)
  (latexEnv := "definition")]
def length_product_series (d : ℕ) (a : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, length_product_term d a n

@[blueprint "def:weighted-reciprocal-term"
  (statement := /-- The weighted summand with numerator $b_n$ is $b_n/\prod_{j=0}^{d-1}a_{n+j}^{w_j}$. -/)
  (title := /-- Weighted reciprocal summands -/)
  (latexEnv := "definition")]
def weighted_reciprocal_term (d : ℕ) (w a b : ℕ → ℕ) (n : ℕ) : ℝ :=
  (b n : ℝ) / (weighted_window_product d w a n : ℝ)

@[blueprint "def:weighted-series-sum"
  (statement := /-- The weighted reciprocal-product series is the infinite sum of the weighted reciprocal terms. -/)
  (title := /-- Weighted series -/)
  (latexEnv := "definition")]
def weighted_series_sum (d : ℕ) (w a b : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, weighted_reciprocal_term d w a b n

@[blueprint "def:weighted-root-polynomial-value"
  (statement := /-- The polynomial value $(x-1)\sum_{j=0}^{d-1}w_jx^j-Wx^{d-1}$ associated to the positive irrationality theorem. -/)
  (title := /-- Weighted root polynomial -/)
  (latexEnv := "definition")]
def weighted_root_polynomial_value (d : ℕ) (w : ℕ → ℕ) (W : ℕ) (x : ℝ) : ℝ :=
  (x - 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * x ^ j) - (W : ℝ) * x ^ (d - 1)

@[blueprint "def:construction-root-polynomial-value"
  (statement := /-- The polynomial value $(x-1)\sum_{j=0}^{d-1}w_jx^j-x^{d-1}$ associated to the rational construction. -/)
  (title := /-- Construction root polynomial -/)
  (latexEnv := "definition")]
def construction_root_polynomial_value (d : ℕ) (w : ℕ → ℕ) (x : ℝ) : ℝ :=
  (x - 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * x ^ j) - x ^ (d - 1)

@[blueprint "def:is-largest-positive-construction-root"
  (statement := /-- A real number $c$ is the largest positive root of the construction polynomial of \cref{def:construction-root-polynomial-value} when it is a positive zero of that polynomial and every other positive zero is at most $c$. -/)
  (title := /-- Largest positive construction root -/)
  (latexEnv := "definition")]
def is_largest_positive_construction_root (d : ℕ) (w : ℕ → ℕ) (c : ℝ) : Prop :=
  IsGreatest {x : ℝ | 0 < x ∧ construction_root_polynomial_value d w x = 0} c

@[blueprint "def:is-weight-maximum"
  (statement := /-- A natural number $W$ is the maximum of the first $d$ weights when it bounds each of them and is attained by one of them. -/)
  (title := /-- Maximum weight predicate -/)
  (latexEnv := "definition")]
def is_weight_maximum (d : ℕ) (w : ℕ → ℕ) (W : ℕ) : Prop :=
  (∀ j : ℕ, j < d → w j ≤ W) ∧ ∃ j : ℕ, j < d ∧ w j = W

@[blueprint "def:weighted-irrationality-hypotheses"
  (statement := /-- The hypotheses of the weighted irrationality theorem: positive length, a positive last weight, a finite maximum weight, the root equation for $c$, positive numerator and denominator sequences, monotonicity of $a_n$, polynomial bounds with $0<\eta<\tau$, and infinite root-scale limsup. -/)
  (title := /-- Weighted irrationality hypotheses -/)
  (latexEnv := "definition")]
def weighted_irrationality_hypotheses (d : ℕ) (w : ℕ → ℕ) (W : ℕ) (c : ℝ)
    (a b : ℕ → ℕ) (η τ : ℝ) : Prop :=
  0 < d ∧
  1 ≤ w (d - 1) ∧
  is_weight_maximum d w W ∧
  1 < c ∧
  weighted_root_polynomial_value d w W c = 0 ∧
  (∀ x : ℝ, 0 < x → weighted_root_polynomial_value d w W x = 0 → x = c) ∧
  positive_nat_seq a ∧
  positive_nat_seq b ∧
  Monotone a ∧
  0 < η ∧
  η < τ ∧
  (∀ n : ℕ, (b n : ℝ) ≤ ((n : ℝ) + 1) ^ η) ∧
  (∀ n : ℕ, ((n : ℝ) + 1) ^ (1 + τ) ≤ (weighted_window_product d w a n : ℝ)) ∧
  limsup_infinite_at_root a c

@[blueprint "def:denominator-clearing-factor"
  (statement := /-- For start-indexed weighted windows of length $d$, the denominator-clearing factor $D_N$ is the product of $a_k^W$ over all indices $0\le k<N+d$. Thus $D_N$ contains every $a_k$ that can occur in a denominator of a summand with initial index at most $N$. -/)
  (title := /-- Denominator-clearing factors -/)
  (latexEnv := "definition")]
def denominator_clearing_factor (d : ℕ) (W : ℕ) (a : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∏ k ∈ Finset.range (N + d), (a k) ^ W

@[blueprint "def:weighted-tail"
  (statement := /-- The tail after $N$ of the weighted series is $\sum_{m\ge 0} z_{N+1+m}$. -/)
  (title := /-- Weighted tails -/)
  (latexEnv := "definition")]
def weighted_tail (d : ℕ) (w a b : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑' m : ℕ, weighted_reciprocal_term d w a b (N + 1 + m)

@[blueprint "def:polynomial-tail-exponent"
  (statement := /-- The exponent $(\tau-\eta)/(1+\tau)$ appearing in the polynomial tail estimate. -/)
  (title := /-- Polynomial tail exponent -/)
  (latexEnv := "definition")]
def polynomial_tail_exponent (η τ : ℝ) : ℝ :=
  (τ - η) / (1 + τ)

@[blueprint "def:large-denominator-case"
  (statement := /-- The large-denominator case holds when infinitely many next denominators dominate a sufficiently high power of the clearing factor. -/)
  (title := /-- Large-denominator case -/)
  (latexEnv := "definition")]
def large_denominator_case (d : ℕ) (w : ℕ → ℕ) (W : ℕ) (a : ℕ → ℕ)
    (η τ : ℝ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ ((1 : ℝ) / (M : ℝ) ≤ polynomial_tail_exponent η τ / 2) ∧
    Filter.Frequently
      (fun N : ℕ =>
        ((denominator_clearing_factor d W a N : ℝ) ^ M ≤
          (weighted_window_product d w a (N + 1) : ℝ))) atTop

@[blueprint "def:exponential-sequence-case"
  (statement := /-- The exponential sequence case holds when every $a_n$ is at least $e^n$. -/)
  (title := /-- Exponential sequence case -/)
  (latexEnv := "definition")]
def exponential_sequence_case (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, Real.exp (n : ℝ) ≤ (a n : ℝ)

@[blueprint "def:mixed-sequence-case"
  (statement := /-- The mixed case is the complement of the large-denominator case together with infinitely many failures of the exponential lower bound. -/)
  (title := /-- Mixed sequence case -/)
  (latexEnv := "definition")]
def mixed_sequence_case (d : ℕ) (w : ℕ → ℕ) (W : ℕ) (a : ℕ → ℕ)
    (η τ : ℝ) : Prop :=
  ¬ large_denominator_case d w W a η τ ∧
    Filter.Frequently (fun n : ℕ => (a n : ℝ) < Real.exp (n : ℝ)) atTop

@[blueprint "def:delta-sequence"
  (statement := /-- The summable auxiliary sequence used for peak selection is $\delta_n=1/(n+1)^2$ in shifted indexing. -/)
  (title := /-- Delta sequence -/)
  (latexEnv := "definition")]
def delta_sequence (n : ℕ) : ℝ :=
  (1 : ℝ) / (((n : ℝ) + 1) ^ 2)

@[blueprint "def:root-scaled-log"
  (statement := /-- The scaled logarithmic height is $\mu_n=\log a_n/c^n$. -/)
  (title := /-- Scaled logarithmic heights -/)
  (latexEnv := "definition")]
def root_scaled_log (a : ℕ → ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  Real.log (a n : ℝ) / c ^ n

@[blueprint "def:is-peak-for"
  (statement := /-- An index $m$ is a peak for $\mu$ and $\delta$ when $\mu_{m+1}$ is larger than $(1+\delta_m)\mu_k$ for every $k\le m$. -/)
  (title := /-- Peak indices -/)
  (latexEnv := "definition")]
def is_peak_for (μ δ : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ k : ℕ, k ≤ m → (1 + δ m) * μ k < μ (m + 1)

@[blueprint "def:admissible-box"
  (statement := /-- A sequence $a_n$ lies in the box $[\beta_n,\gamma_n]$ if each term satisfies $\beta_n\le a_n\le\gamma_n$. -/)
  (title := /-- Admissible boxes -/)
  (latexEnv := "definition")]
def admissible_box (β γ a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, β n ≤ a n ∧ a n ≤ γ n

@[blueprint "def:rational-value-set"
  (statement := /-- The set of all weighted sums obtained from sequences lying in a prescribed admissible box. -/)
  (title := /-- Box value sets -/)
  (latexEnv := "definition")]
def rational_value_set (d : ℕ) (w β γ : ℕ → ℕ) : Set ℝ :=
  {x : ℝ | ∃ a : ℕ → ℕ, admissible_box β γ a ∧
    x = weighted_series_sum d w a (fun _ => 1)}

@[blueprint "def:construction-limit-condition"
  (statement := /-- The limit condition used in the interval construction compares consecutive lower and upper endpoints with the last lower-endpoint ratio and tends to $+\infty$. -/)
  (title := /-- Construction limit condition -/)
  (latexEnv := "definition")]
def construction_limit_condition (d : ℕ) (w β γ : ℕ → ℕ) : Prop :=
  Tendsto
    (fun n : ℕ =>
      (∏ j ∈ Finset.range (d - 1),
        (((β (n + j) : ℝ) / (γ (n + j + 1) : ℝ)) ^ (w j))) *
      (((β (n + d - 1) : ℝ) / (β (n + d) : ℝ)) ^ (w (d - 1))) *
      (β (n + d - 1) : ℝ)) atTop atTop

@[blueprint "def:construction-bounds"
  (statement := /-- The hypotheses of the interval construction: positive and monotone lower and upper bounds, pointwise containment, convergence of the lower endpoint series, vanishing endpoint ratio, and the construction limit condition. -/)
  (title := /-- Construction bounds -/)
  (latexEnv := "definition")]
def construction_bounds (d : ℕ) (w β γ : ℕ → ℕ) : Prop :=
  0 < d ∧
  1 ≤ w (d - 1) ∧
  positive_nat_seq β ∧
  positive_nat_seq γ ∧
  Monotone β ∧
  Monotone γ ∧
  (∀ n : ℕ, β n ≤ γ n) ∧
  Summable (fun n : ℕ => (1 : ℝ) / (weighted_window_product d w β n : ℝ)) ∧
  Tendsto (fun n : ℕ => (β n : ℝ) / (γ n : ℝ)) atTop (𝓝 0) ∧
  construction_limit_condition d w β γ

@[blueprint "def:lower-construction-bound"
  (statement := /-- The lower endpoint sequence $\beta_n=\lfloor C^{c^{n+1}+(n+1)^2+1}\rfloor$ in shifted indexing. -/)
  (title := /-- Lower construction bounds -/)
  (latexEnv := "definition")]
def lower_construction_bound (C c : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (C ^ (c ^ (n + 1) + ((n : ℝ) + 1) ^ 2 + 1))

@[blueprint "def:upper-construction-bound"
  (statement := /-- The upper endpoint sequence $\gamma_n=\lfloor C^{c^{n+1}+(n+1)^2+(n+1)}\rfloor$ in shifted indexing. -/)
  (title := /-- Upper construction bounds -/)
  (latexEnv := "definition")]
def upper_construction_bound (C c : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (C ^ (c ^ (n + 1) + ((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)))

@[blueprint "lem:mahler-criterion-for-real-series"
  (statement := /-- Let $z_n$ be a non-negative real series with sum $S$, with positive terms arbitrarily far out. Suppose $D_N$ are positive integers such that $D_N\sum_{n\le N}z_n$ is an integer for every $N$. If $D_N(S-\sum_{n\le N}z_n)$ has limit inferior zero, then $S$ is irrational. -/)
  (proof := /-- Suppose $S$ is the real value of a rational number $q$. For every $N$, non-negativity of the terms, the existence of positive terms arbitrarily far out, and the identity $\mathrm{HasSum}(z,S)$ show that the tail $S-\sum_{n\le N}z_n$ is strictly positive. If $m_N$ is the integer equal to $D_N\sum_{n\le N}z_n$, then $D_N(S-\sum_{n\le N}z_n)=D_Nq-m_N$. Writing $q$ in lowest terms with denominator $q_{\mathrm{den}}$, this positive number is an integer divided by $q_{\mathrm{den}}$, and hence is at least $1/q_{\mathrm{den}}$. Thus the scaled-tail sequence is eventually never below $1/q_{\mathrm{den}}$, contradicting \cref{def:has-zero-liminf-at-top}. -/)
  (title := /-- Mahler's irrationality criterion -/)
  (latexEnv := "lemma")]
lemma mahler_criterion_for_real_series (z : ℕ → ℝ) (S : ℝ) (D : ℕ → ℕ)
    (hz_nonneg : ∀ n : ℕ, 0 ≤ z n)
    (hz_pos_inf : Filter.Frequently (fun n : ℕ => 0 < z n) atTop)
    (hS : HasSum z S)
    (hD_pos : ∀ N : ℕ, 0 < D N)
    (hD_int : ∀ N : ℕ, ∃ m : ℤ,
      (D N : ℝ) * (∑ n ∈ Finset.range (N + 1), z n) = (m : ℝ))
    (h_tail_zero : has_zero_liminf_at_top
      (fun N : ℕ => (D N : ℝ) * (S - ∑ n ∈ Finset.range (N + 1), z n))) :
    Irrational S := by
  rw [Irrational]
  rintro ⟨q, rfl⟩
  let ε : ℝ := (1 : ℝ) / (q.den : ℝ)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    positivity
  have htail_pos :
      ∀ N : ℕ, 0 < (q : ℝ) - ∑ n ∈ Finset.range (N + 1), z n := by
    intro N
    have hsum : Summable z := hS.summable
    have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
    have htotal : (∑' n : ℕ, z n) = (q : ℝ) := hS.tsum_eq
    have htail_eq :
        (q : ℝ) - ∑ n ∈ Finset.range (N + 1), z n =
          ∑' k : ℕ, z (k + (N + 1)) := by
      rw [← htotal]
      linarith [hsplit]
    rw [htail_eq]
    have htail_summable : Summable (fun k : ℕ => z (k + (N + 1))) := by
      exact (summable_nat_add_iff (f := z) (N + 1)).2 hsum
    have htail_nonneg : ∀ k : ℕ, 0 ≤ z (k + (N + 1)) := by
      intro k
      exact hz_nonneg _
    rcases hz_pos_inf.forall_exists_of_atTop (N + 1) with ⟨n, hn_ge, hn_pos⟩
    let k : ℕ := n - (N + 1)
    have hk : k + (N + 1) = n := by
      dsimp [k]
      exact Nat.sub_add_cancel hn_ge
    exact htail_summable.tsum_pos htail_nonneg k (by rwa [hk])
  have hrat_sub_int_lower :
      ∀ (E : ℕ) (m : ℤ),
        0 < (E : ℝ) * (q : ℝ) - (m : ℝ) →
          ε ≤ (E : ℝ) * (q : ℝ) - (m : ℝ) := by
    intro E m hpos
    dsimp [ε]
    let A : ℤ := (E : ℤ) * q.num - m * (q.den : ℤ)
    have hq_real : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
      calc
        (q : ℝ) = (((q.num : ℚ) / (q.den : ℚ) : ℚ) : ℝ) := by
          rw [Rat.num_div_den]
        _ = (q.num : ℝ) / (q.den : ℝ) := by
          norm_num
    have hrepr :
        (E : ℝ) * (q : ℝ) - (m : ℝ) = (A : ℝ) / (q.den : ℝ) := by
      have hA_cast :
          (A : ℝ) = (E : ℝ) * (q.num : ℝ) - (m : ℝ) * (q.den : ℝ) := by
        dsimp [A]
        norm_num [Int.cast_sub, Int.cast_mul]
      rw [hq_real, hA_cast]
      field_simp [show ((q.den : ℝ) ≠ 0) by positivity]
    have hA_pos_real : 0 < (A : ℝ) := by
      have hden_pos : 0 < (q.den : ℝ) := by
        positivity
      have : 0 < (A : ℝ) / (q.den : ℝ) := by
        rwa [← hrepr]
      exact (div_pos_iff_of_pos_right hden_pos).mp this
    have hA_pos_int : 0 < A := by
      exact_mod_cast hA_pos_real
    have hA_ge_one : (1 : ℤ) ≤ A := by
      omega
    have hA_ge_one_real : (1 : ℝ) ≤ (A : ℝ) := by
      exact_mod_cast hA_ge_one
    have hden_nonneg : 0 ≤ (q.den : ℝ) := by
      positivity
    have hdiv : (1 : ℝ) / (q.den : ℝ) ≤ (A : ℝ) / (q.den : ℝ) := by
      exact div_le_div_of_nonneg_right hA_ge_one_real hden_nonneg
    rwa [← hrepr] at hdiv
  have htail_lower :
      ∀ N : ℕ,
        ε ≤ (D N : ℝ) * ((q : ℝ) - ∑ n ∈ Finset.range (N + 1), z n) := by
    intro N
    rcases hD_int N with ⟨m, hm⟩
    have hD_pos_real : 0 < (D N : ℝ) := by
      exact_mod_cast hD_pos N
    have hscaled_pos :
        0 < (D N : ℝ) * ((q : ℝ) - ∑ n ∈ Finset.range (N + 1), z n) := by
      exact mul_pos hD_pos_real (htail_pos N)
    have hscaled_eq :
        (D N : ℝ) * ((q : ℝ) - ∑ n ∈ Finset.range (N + 1), z n) =
          (D N : ℝ) * (q : ℝ) - (m : ℝ) := by
      calc
        (D N : ℝ) * ((q : ℝ) - ∑ n ∈ Finset.range (N + 1), z n)
            = (D N : ℝ) * (q : ℝ) -
                (D N : ℝ) * (∑ n ∈ Finset.range (N + 1), z n) := by
              ring
        _ = (D N : ℝ) * (q : ℝ) - (m : ℝ) := by
              rw [hm]
    have hpos : 0 < (D N : ℝ) * (q : ℝ) - (m : ℝ) := by
      rwa [← hscaled_eq]
    have hlower := hrat_sub_int_lower (D N) m hpos
    rwa [← hscaled_eq] at hlower
  have hnot_freq :
      ¬ Filter.Frequently
        (fun N : ℕ =>
          (D N : ℝ) * ((q : ℝ) - ∑ n ∈ Finset.range (N + 1), z n) < ε) atTop := by
    rw [Filter.not_frequently]
    exact Filter.Eventually.of_forall fun N => not_lt.mpr (htail_lower N)
  exact hnot_freq (h_tail_zero ε hε_pos)

@[blueprint "lem:dyadic-tail-pseries-bound"
  (statement := /-- For every $\beta>0$ there is a constant $C>0$ such that, for all natural numbers $1\le Q\le R$, one has $\sum_{k=Q}^R (k+1)^{-1-\beta}\le C/Q^\beta$. -/)
  (proof := /-- Compare the decreasing function $t\mapsto t^{-1-\beta}$ with its upper integral on $[Q,R+1]$. The integral is $(Q^{-\beta}-(R+1)^{-\beta})/\beta$, which is at most $Q^{-\beta}/\beta$. -/)
  (title := /-- A finite p-series tail bound -/)
  (latexEnv := "lemma")]
lemma dyadic_tail_pseries_bound (β : ℝ) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ Q R : ℕ, 1 ≤ Q → Q ≤ R →
        ∑ k ∈ Finset.Icc Q R, (((k : ℝ) + 1) ^ (-(1 + β))) ≤
          C / ((Q : ℝ) ^ β) := by
  refine ⟨1 / β, by positivity, ?_⟩
  intro Q R hQ hQR
  have hQpos_nat : 0 < Q := lt_of_lt_of_le Nat.zero_lt_one hQ
  have hQpos : 0 < (Q : ℝ) := by
    exact_mod_cast hQpos_nat
  have hQR' : Q ≤ R + 1 := by omega
  have hQleR1 : (Q : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by
    exact_mod_cast hQR'
  have hexp_nonpos : -(1 + β) ≤ 0 := by
    linarith
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-(1 + β)))
      (Set.Icc (Q : ℝ) ((R + 1 : ℕ) : ℝ)) := by
    intro a ha b hb hab
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hQpos ha.1) hab hexp_nonpos
  have hsum_int :
      (∑ k ∈ Finset.Ico Q (R + 1), (((k + 1 : ℕ) : ℝ) ^ (-(1 + β)))) ≤
        ∫ t in (Q : ℝ)..((R + 1 : ℕ) : ℝ), t ^ (-(1 + β)) := by
    exact AntitoneOn.sum_le_integral_Ico (a := Q) (b := R + 1) hQR' hanti
  have hsum_int' :
      (∑ k ∈ Finset.Icc Q R, (((k : ℝ) + 1) ^ (-(1 + β)))) ≤
        ∫ t in (Q : ℝ)..((R + 1 : ℕ) : ℝ), t ^ (-(1 + β)) := by
    simpa [Finset.Ico_succ_right_eq_Icc, Nat.cast_add, Nat.cast_one] using hsum_int
  have hzero_not_mem : (0 : ℝ) ∉ Set.uIcc (Q : ℝ) ((R + 1 : ℕ) : ℝ) := by
    rw [Set.uIcc_of_le hQleR1]
    intro hmem
    exact not_lt_of_ge hmem.1 hQpos
  have hintegral :
      ∫ t in (Q : ℝ)..((R + 1 : ℕ) : ℝ), t ^ (-(1 + β)) =
        ((((R + 1 : ℕ) : ℝ) ^ (-β) - (Q : ℝ) ^ (-β)) / (-β)) := by
    have hpow := integral_rpow (a := (Q : ℝ)) (b := ((R + 1 : ℕ) : ℝ))
      (r := -(1 + β)) (Or.inr ⟨by linarith, hzero_not_mem⟩)
    have hexp : -(1 + β) + 1 = -β := by ring
    simpa [hexp] using hpow
  have h_int_le :
      ∫ t in (Q : ℝ)..((R + 1 : ℕ) : ℝ), t ^ (-(1 + β)) ≤
        (1 / β) / ((Q : ℝ) ^ β) := by
    rw [hintegral]
    have hRnonneg : 0 ≤ ((R + 1 : ℕ) : ℝ) ^ (-β) := by positivity
    have hrewrite :
        ((((R + 1 : ℕ) : ℝ) ^ (-β) - (Q : ℝ) ^ (-β)) / (-β)) =
          (((Q : ℝ) ^ (-β) - ((R + 1 : ℕ) : ℝ) ^ (-β)) / β) := by
      ring
    rw [hrewrite]
    calc
      (((Q : ℝ) ^ (-β) - ((R + 1 : ℕ) : ℝ) ^ (-β)) / β)
          ≤ ((Q : ℝ) ^ (-β)) / β := by
            exact div_le_div_of_nonneg_right (sub_le_self _ hRnonneg) hβ.le
      _ = (1 / β) / ((Q : ℝ) ^ β) := by
            rw [Real.rpow_neg hQpos.le]
            ring
  exact le_trans hsum_int' h_int_le

@[blueprint "lem:dyadic-tail-floor-half-bound"
  (statement := /-- If $T\ge2$, then $T/2\le \lfloor T\rfloor$. -/)
  (proof := /-- Since $T<\lfloor T\rfloor+1$ and $T/2\le T-1$ for $T\ge2$, the claim follows by transitivity. -/)
  (title := /-- The floor of a large real is at least half -/)
  (latexEnv := "lemma")]
lemma dyadic_tail_floor_half_bound (T : ℝ) (hT : 2 ≤ T) :
    T / 2 ≤ (Nat.floor T : ℝ) := by
  have hhalf : T / 2 ≤ T - 1 := by linarith
  have hlt : T - 1 < (Nat.floor T : ℝ) := by
    have h := Nat.lt_floor_add_one T
    linarith
  exact le_of_lt (lt_of_le_of_lt hhalf hlt)

@[blueprint "lem:dyadic-tail-floor-power-reciprocal-bound"
  (statement := /-- If $\beta\ge0$ and $T\ge2$, then $1/\lfloor T\rfloor^\beta\le 2^\beta/T^\beta$. -/)
  (proof := /-- By \cref{lem:dyadic-tail-floor-half-bound}, $T/2\le\lfloor T\rfloor$. Raising to the non-negative exponent $\beta$ and inverting gives the result, after rewriting $(T/2)^\beta$ as $T^\beta/2^\beta$. -/)
  (title := /-- Reciprocal power bound for the floor -/)
  (latexEnv := "lemma")]
lemma dyadic_tail_floor_power_reciprocal_bound (β T : ℝ)
    (hβ : 0 ≤ β) (hT : 2 ≤ T) :
    1 / ((Nat.floor T : ℝ) ^ β) ≤ (2 : ℝ) ^ β / (T ^ β) := by
  have hTpos : 0 < T := by linarith
  have hfloor_half := dyadic_tail_floor_half_bound T hT
  have hfloor_pos : 0 < (Nat.floor T : ℝ) := by
    linarith
  have hhalf_pos : 0 < T / 2 := by positivity
  have hpow_le : (T / 2) ^ β ≤ (Nat.floor T : ℝ) ^ β := by
    exact Real.rpow_le_rpow hhalf_pos.le hfloor_half hβ
  have hinv_le : 1 / ((Nat.floor T : ℝ) ^ β) ≤ 1 / ((T / 2) ^ β) := by
    have hpow_half_pos : 0 < (T / 2) ^ β := Real.rpow_pos_of_pos hhalf_pos β
    have hpow_floor_pos : 0 < (Nat.floor T : ℝ) ^ β := Real.rpow_pos_of_pos hfloor_pos β
    exact one_div_le_one_div_of_le hpow_half_pos hpow_le
  have hrewrite : 1 / ((T / 2) ^ β) = (2 : ℝ) ^ β / (T ^ β) := by
    rw [Real.div_rpow hTpos.le (by positivity : (0 : ℝ) ≤ 2) β]
    field_simp [Real.rpow_pos_of_pos hTpos β, Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2) β]
  exact le_trans hinv_le (le_of_eq hrewrite)

@[blueprint "lem:dyadic-tail-threshold-early-algebra"
  (statement := /-- For $A>0$ and $1+\tau>0$, if $T=A^{1/(1+\tau)}$, then $T T^\eta/A=1/A^{(\tau-\eta)/(1+\tau)}$. -/)
  (proof := /-- Combine powers of the positive number $T$, substitute $T=A^{1/(1+\tau)}$, use the real-power multiplication and subtraction laws, and simplify the exponent. -/)
  (title := /-- Early-threshold power algebra -/)
  (latexEnv := "lemma")]
lemma dyadic_tail_threshold_early_algebra (η τ A : ℝ)
    (hA : 0 < A) (hτ : 0 < 1 + τ) :
    let T : ℝ := A ^ ((1 : ℝ) / (1 + τ))
    T * T ^ η / A = 1 / (A ^ polynomial_tail_exponent η τ) := by
  intro T
  have hTpos : 0 < T := Real.rpow_pos_of_pos hA _
  calc
    T * T ^ η / A = T ^ (1 + η) / A := by
      rw [Real.rpow_add hTpos 1 η, Real.rpow_one]
    _ = A ^ (((1 : ℝ) / (1 + τ)) * (1 + η)) / A := by
      rw [show T = A ^ ((1 : ℝ) / (1 + τ)) by rfl]
      rw [← Real.rpow_mul hA.le]
    _ = A ^ (((1 : ℝ) / (1 + τ)) * (1 + η) - 1) := by
      rw [Real.rpow_sub hA (((1 : ℝ) / (1 + τ)) * (1 + η)) 1, Real.rpow_one]
    _ = A ^ (-(polynomial_tail_exponent η τ)) := by
      congr 1
      rw [polynomial_tail_exponent]
      field_simp [ne_of_gt hτ]
      ring
    _ = 1 / (A ^ polynomial_tail_exponent η τ) := by
      rw [Real.rpow_neg hA.le, one_div]

@[blueprint "lem:dyadic-tail-threshold-late-algebra"
  (statement := /-- For $A>0$ and $1+\tau>0$, if $T=A^{1/(1+\tau)}$, then $T^{\tau-\eta}=A^{(\tau-\eta)/(1+\tau)}$. -/)
  (proof := /-- This is the real-power multiplication law applied to the positive base $A$, followed by the definition of the polynomial tail exponent. -/)
  (title := /-- Late-threshold power algebra -/)
  (latexEnv := "lemma")]
lemma dyadic_tail_threshold_late_algebra (η τ A : ℝ)
    (hA : 0 < A) (hτ : 0 < 1 + τ) :
    let T : ℝ := A ^ ((1 : ℝ) / (1 + τ))
    T ^ (τ - η) = A ^ polynomial_tail_exponent η τ := by
  intro T
  calc
    T ^ (τ - η) = A ^ (((1 : ℝ) / (1 + τ)) * (τ - η)) := by
      rw [show T = A ^ ((1 : ℝ) / (1 + τ)) by rfl]
      rw [← Real.rpow_mul hA.le]
    _ = A ^ polynomial_tail_exponent η τ := by
      congr 1
      rw [polynomial_tail_exponent]
      field_simp [ne_of_gt hτ]

@[blueprint "lem:dyadic-tail-polynomial-bound"
  (statement := /-- For real numbers $0\le\eta<\tau$ there is a constant $C>0$, depending only on $\eta$ and $\tau$, such that the following holds for all sequences $x,y:\mathbb N\to\mathbb R$ and all natural numbers $Q,R$ with $1\le Q\le R$. If $x$ is non-decreasing, if $x_k>0$ and $y_k\ge0$ for every $Q\le k\le R$, if $y_k\le (k+1)^\eta$ for every $Q\le k\le R$, and if $(k+1)^{1+\tau}\le x_k$ for every $Q\le k\le R$, then $\sum_{k=Q}^R y_k/x_k\le C/(x_Q)^{(\tau-\eta)/(1+\tau)}$. -/)
  (proof := /-- Put $A=x_Q$ and $T=A^{1/(1+\tau)}$, and split the interval at $M=\lfloor T\rfloor$. On the part $k<M$, monotonicity gives $x_k\ge A$, while $k+1\le M\le T$ gives $y_k\le T^\eta$; hence this part is at most $T T^\eta/A$, which equals $A^{-(\tau-\eta)/(1+\tau)}$ by \cref{lem:dyadic-tail-threshold-early-algebra}. On the part $k\ge M$, the polynomial lower bound gives $y_k/x_k\le (k+1)^{-1-(\tau-\eta)}$. Applying \cref{lem:dyadic-tail-pseries-bound} from $M$ to $R$ and using \cref{lem:dyadic-tail-floor-power-reciprocal-bound} bounds this part by a constant multiple of $T^{-(\tau-\eta)}$, which is $A^{-(\tau-\eta)/(1+\tau)}$ by \cref{lem:dyadic-tail-threshold-late-algebra}. Adding the two estimates gives the asserted constant. -/)
  (title := /-- Polynomial dyadic tail estimate -/)
  (latexEnv := "lemma")]
lemma dyadic_tail_polynomial_bound (η τ : ℝ)
    (hη : 0 ≤ η)
    (hητ : η < τ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x y : ℕ → ℝ) (Q R : ℕ),
        1 ≤ Q →
        Q ≤ R →
        Monotone x →
        (∀ k : ℕ, Q ≤ k → k ≤ R → 0 < x k) →
        (∀ k : ℕ, Q ≤ k → k ≤ R → 0 ≤ y k) →
        (∀ k : ℕ, Q ≤ k → k ≤ R → y k ≤ ((k : ℝ) + 1) ^ η) →
        (∀ k : ℕ, Q ≤ k → k ≤ R → ((k : ℝ) + 1) ^ (1 + τ) ≤ x k) →
        ∑ k ∈ Finset.Icc Q R, y k / x k ≤
          C / ((x Q) ^ polynomial_tail_exponent η τ) := by
  have hτpos : 0 < τ := lt_of_le_of_lt hη hητ
  have hτ1pos : 0 < 1 + τ := by linarith
  have hβpos : 0 < τ - η := sub_pos.mpr hητ
  rcases dyadic_tail_pseries_bound (τ - η) hβpos with ⟨Ctail, hCtail_pos, hCtail⟩
  refine ⟨1 + Ctail * (2 : ℝ) ^ (τ - η), by positivity, ?_⟩
  intro x y Q R hQ hQR hxmono hxpos hy_nonneg hy_bound hxpoly
  let A : ℝ := x Q
  let T : ℝ := A ^ ((1 : ℝ) / (1 + τ))
  let M : ℕ := Nat.floor T
  have hApos : 0 < A := hxpos Q le_rfl hQR
  have hTpos : 0 < T := Real.rpow_pos_of_pos hApos _
  have hT_nonneg : 0 ≤ T := hTpos.le
  have hQpos_nat : 0 < Q := lt_of_lt_of_le Nat.zero_lt_one hQ
  have hQ1pos : 0 < ((Q : ℝ) + 1) := by positivity
  have hQ1_nonneg : 0 ≤ ((Q : ℝ) + 1) := hQ1pos.le
  have hT_ge_Q1 : (Q : ℝ) + 1 ≤ T := by
    have hbase := hxpoly Q le_rfl hQR
    have hpow_le : (((Q : ℝ) + 1) ^ (1 + τ)) ^ ((1 : ℝ) / (1 + τ)) ≤
        A ^ ((1 : ℝ) / (1 + τ)) := by
      exact Real.rpow_le_rpow (Real.rpow_nonneg hQ1_nonneg _) hbase (by positivity)
    simpa [A, T, Real.rpow_rpow_inv hQ1_nonneg (ne_of_gt hτ1pos)] using hpow_le
  have hT_ge_two : 2 ≤ T := by
    have hQ1_ge_two : (2 : ℝ) ≤ (Q : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hQ
    exact le_trans hQ1_ge_two hT_ge_Q1
  have hM_ge_one : 1 ≤ M := by
    have hfloor_two : 2 ≤ M := by
      rw [Nat.le_floor_iff' (by norm_num : (2 : ℕ) ≠ 0)]
      exact hT_ge_two
    exact le_trans (by norm_num) hfloor_two
  have hM_le_T : (M : ℝ) ≤ T := Nat.floor_le hT_nonneg
  have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := Finset.Icc Q R) (p := fun k : ℕ => k < M) (f := fun k => y k / x k)
  rw [← hsplit]
  have hearly :
      ∑ k ∈ (Finset.Icc Q R).filter (fun k : ℕ => k < M), y k / x k ≤
        1 / (A ^ polynomial_tail_exponent η τ) := by
    have hcard_le : ((Finset.Icc Q R).filter (fun k : ℕ => k < M)).card ≤ M := by
      have hcard_le' : ((Finset.Icc Q R).filter (fun k : ℕ => k < M)).card ≤ (Finset.range M).card := by
        refine Finset.card_le_card ?_
        intro k hk
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      simpa using hcard_le'
    have hterm : ∀ k ∈ (Finset.Icc Q R).filter (fun k : ℕ => k < M),
        y k / x k ≤ T ^ η / A := by
      intro k hk
      have hkIcc := (Finset.mem_filter.mp hk).1
      have hklt := (Finset.mem_filter.mp hk).2
      rcases Finset.mem_Icc.mp hkIcc with ⟨hkQ, hkR⟩
      have hxQ_le : A ≤ x k := by
        exact hxmono hkQ
      have hxk_pos : 0 < x k := hxpos k hkQ hkR
      have hyk_nonneg : 0 ≤ y k := hy_nonneg k hkQ hkR
      have hyk_bound : y k ≤ ((k : ℝ) + 1) ^ η := hy_bound k hkQ hkR
      have hk1_nonneg : 0 ≤ (k : ℝ) + 1 := by positivity
      have hk1_le_T : (k : ℝ) + 1 ≤ T := by
        have hsucc_le : k + 1 ≤ M := Nat.succ_le_of_lt hklt
        have hsucc_le_real : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hsucc_le
        simpa [Nat.cast_add, Nat.cast_one] using le_trans hsucc_le_real hM_le_T
      have hpow_le : ((k : ℝ) + 1) ^ η ≤ T ^ η :=
        Real.rpow_le_rpow hk1_nonneg hk1_le_T hη
      calc
        y k / x k ≤ ((k : ℝ) + 1) ^ η / A := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          have hinv_le : (x k)⁻¹ ≤ A⁻¹ := (inv_le_inv₀ hxk_pos hApos).2 hxQ_le
          have hinvx_nonneg : 0 ≤ (x k)⁻¹ := inv_nonneg.mpr hxk_pos.le
          have hpow_nonneg : 0 ≤ ((k : ℝ) + 1) ^ η := Real.rpow_nonneg hk1_nonneg _
          exact mul_le_mul hyk_bound hinv_le hinvx_nonneg hpow_nonneg
        _ ≤ T ^ η / A := by
          exact div_le_div_of_nonneg_right hpow_le hApos.le
    have hconst_nonneg : 0 ≤ T ^ η / A := by positivity
    calc
      ∑ k ∈ (Finset.Icc Q R).filter (fun k : ℕ => k < M), y k / x k
          ≤ ∑ k ∈ (Finset.Icc Q R).filter (fun k : ℕ => k < M), T ^ η / A := by
            exact Finset.sum_le_sum hterm
      _ = (((Finset.Icc Q R).filter (fun k : ℕ => k < M)).card : ℝ) * (T ^ η / A) := by
            simp
      _ ≤ (M : ℝ) * (T ^ η / A) := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hconst_nonneg
      _ ≤ T * (T ^ η / A) := by
            exact mul_le_mul_of_nonneg_right hM_le_T hconst_nonneg
      _ = T * T ^ η / A := by ring
      _ = 1 / (A ^ polynomial_tail_exponent η τ) := by
            simpa [T] using dyadic_tail_threshold_early_algebra η τ A hApos hτ1pos
  have hlate :
      ∑ k ∈ (Finset.Icc Q R).filter (fun k : ℕ => ¬ k < M), y k / x k ≤
        (Ctail * (2 : ℝ) ^ (τ - η)) / (A ^ polynomial_tail_exponent η τ) := by
    by_cases hMR : M ≤ R
    · have hterm : ∀ k ∈ (Finset.Icc Q R).filter (fun k : ℕ => ¬ k < M),
          y k / x k ≤ ((k : ℝ) + 1) ^ (-(1 + (τ - η))) := by
        intro k hk
        have hkIcc := (Finset.mem_filter.mp hk).1
        rcases Finset.mem_Icc.mp hkIcc with ⟨hkQ, hkR⟩
        have hxk_pos : 0 < x k := hxpos k hkQ hkR
        have hyk_nonneg : 0 ≤ y k := hy_nonneg k hkQ hkR
        have hyk_bound : y k ≤ ((k : ℝ) + 1) ^ η := hy_bound k hkQ hkR
        have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
        have hk1_nonneg : 0 ≤ (k : ℝ) + 1 := hk1_pos.le
        have hden_pos : 0 < ((k : ℝ) + 1) ^ (1 + τ) := Real.rpow_pos_of_pos hk1_pos _
        have hden_le : ((k : ℝ) + 1) ^ (1 + τ) ≤ x k := hxpoly k hkQ hkR
        calc
          y k / x k ≤ ((k : ℝ) + 1) ^ η / ((k : ℝ) + 1) ^ (1 + τ) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            have hinv_le : (x k)⁻¹ ≤ (((k : ℝ) + 1) ^ (1 + τ))⁻¹ :=
              (inv_le_inv₀ hxk_pos hden_pos).2 hden_le
            have hinvx_nonneg : 0 ≤ (x k)⁻¹ := inv_nonneg.mpr hxk_pos.le
            have hpow_nonneg : 0 ≤ ((k : ℝ) + 1) ^ η := Real.rpow_nonneg hk1_nonneg _
            exact mul_le_mul hyk_bound hinv_le hinvx_nonneg hpow_nonneg
          _ = ((k : ℝ) + 1) ^ (-(1 + (τ - η))) := by
            rw [← Real.rpow_sub hk1_pos η (1 + τ)]
            congr 1
            ring
      have hlate_to_model :
          ∑ k ∈ (Finset.Icc Q R).filter (fun k : ℕ => ¬ k < M), y k / x k ≤
            ∑ k ∈ (Finset.Icc Q R).filter (fun k : ℕ => ¬ k < M),
              ((k : ℝ) + 1) ^ (-(1 + (τ - η))) := by
        exact Finset.sum_le_sum hterm
      have hsubset : (Finset.Icc Q R).filter (fun k : ℕ => ¬ k < M) ⊆ Finset.Icc M R := by
        intro k hk
        have hkIcc := (Finset.mem_filter.mp hk).1
        have hnotlt := (Finset.mem_filter.mp hk).2
        rcases Finset.mem_Icc.mp hkIcc with ⟨_, hkR⟩
        exact Finset.mem_Icc.mpr ⟨Nat.not_lt.mp hnotlt, hkR⟩
      have hmodel_subset :
          ∑ k ∈ (Finset.Icc Q R).filter (fun k : ℕ => ¬ k < M),
              ((k : ℝ) + 1) ^ (-(1 + (τ - η))) ≤
            ∑ k ∈ Finset.Icc M R, ((k : ℝ) + 1) ^ (-(1 + (τ - η))) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsubset ?_
        intro k hkMR hknot
        positivity
      have hpseries := hCtail M R hM_ge_one hMR
      have hfloor_rec := dyadic_tail_floor_power_reciprocal_bound (τ - η) T hβpos.le hT_ge_two
      have htail_scale : Ctail / ((M : ℝ) ^ (τ - η)) ≤
          (Ctail * (2 : ℝ) ^ (τ - η)) / (A ^ polynomial_tail_exponent η τ) := by
        have hTpow := dyadic_tail_threshold_late_algebra η τ A hApos hτ1pos
        calc
          Ctail / ((M : ℝ) ^ (τ - η)) = Ctail * (1 / ((M : ℝ) ^ (τ - η))) := by ring
          _ ≤ Ctail * ((2 : ℝ) ^ (τ - η) / (T ^ (τ - η))) := by
                exact mul_le_mul_of_nonneg_left hfloor_rec hCtail_pos.le
          _ = (Ctail * (2 : ℝ) ^ (τ - η)) / (T ^ (τ - η)) := by ring
          _ = (Ctail * (2 : ℝ) ^ (τ - η)) / (A ^ polynomial_tail_exponent η τ) := by
                rw [hTpow]
      exact le_trans hlate_to_model (le_trans hmodel_subset (le_trans hpseries htail_scale))
    · have hempty : (Finset.Icc Q R).filter (fun k : ℕ => ¬ k < M) = ∅ := by
        ext k
        constructor
        · intro hk
          have hkIcc := (Finset.mem_filter.mp hk).1
          have hnotlt := (Finset.mem_filter.mp hk).2
          rcases Finset.mem_Icc.mp hkIcc with ⟨_, hkR⟩
          exact False.elim (hMR (le_trans (Nat.not_lt.mp hnotlt) hkR))
        · intro hk
          simp at hk
      rw [hempty]
      simp
      positivity
  calc
    (∑ k ∈ (Finset.Icc Q R).filter (fun k : ℕ => k < M), y k / x k) +
        ∑ k ∈ (Finset.Icc Q R).filter (fun k : ℕ => ¬ k < M), y k / x k
        ≤ 1 / (A ^ polynomial_tail_exponent η τ) +
            (Ctail * (2 : ℝ) ^ (τ - η)) / (A ^ polynomial_tail_exponent η τ) := by
          exact add_le_add hearly hlate
    _ = (1 + Ctail * (2 : ℝ) ^ (τ - η)) /
        (A ^ polynomial_tail_exponent η τ) := by ring

@[blueprint "lem:dyadic-tail-exponential-rpow-le-ceil"
  (statement := /-- If $1\le t$, then $t^\eta\le t^{\lceil\eta\rceil}$, where the exponent on the right is a natural-number power. -/)
  (proof := /-- This is monotonicity of real powers in the exponent, together with the defining inequality $\eta\le\lceil\eta\rceil$. -/)
  (title := /-- Bounding a real power by a ceiling power -/)
  (latexEnv := "lemma")]
lemma dyadic_tail_exponential_rpow_le_ceil (η t : ℝ) (ht : 1 ≤ t) :
    t ^ η ≤ t ^ (⌈η⌉₊ : ℕ) := by
  calc
    t ^ η ≤ t ^ (⌈η⌉₊ : ℝ) := by
      exact Real.rpow_le_rpow_of_exponent_le ht (Nat.le_ceil η)
    _ = t ^ (⌈η⌉₊ : ℕ) := by
      rw [Real.rpow_natCast]

@[blueprint "lem:dyadic-tail-exponential-shifted-poly-exp-summable"
  (statement := /-- For every natural number $m$, the series $\sum_{n\ge0}(n+1)^m e^{-n}$ converges. -/)
  (proof := /-- Apply the standard summability of $n^m e^{-n}$ and shift the index by one; multiplying by the fixed factor $e$ gives the displayed shifted form. -/)
  (title := /-- Summability of shifted polynomial-exponential terms -/)
  (latexEnv := "lemma")]
lemma dyadic_tail_exponential_shifted_poly_exp_summable (m : ℕ) :
    Summable (fun n : ℕ => (((n : ℝ) + 1) ^ m) * Real.exp (-(n : ℝ))) := by
  let f : ℕ → ℝ := fun n => (n : ℝ) ^ m * Real.exp (-(1 : ℝ) * (n : ℝ))
  have hf : Summable f := by
    simpa [f] using (Real.summable_pow_mul_exp_neg_nat_mul m (by norm_num : (0 : ℝ) < 1))
  have hshift : Summable (fun n : ℕ => f (n + 1)) := (summable_nat_add_iff 1).2 hf
  have hscaled : Summable (fun n : ℕ => Real.exp 1 * f (n + 1)) := hshift.mul_left (Real.exp 1)
  convert hscaled using 1
  ext n
  dsimp [f]
  norm_num only [Nat.cast_add, Nat.cast_one, one_mul]
  rw [← mul_assoc, mul_comm (Real.exp 1) (((n : ℝ) + 1) ^ m), mul_assoc, ← Real.exp_add]
  congr 1
  ring_nf

@[blueprint "lem:dyadic-tail-exponential-finite-sum-le-shifted-tsum"
  (statement := /-- Every finite subsum of $(n+1)^m e^{-n}$ is bounded above by the full infinite sum. -/)
  (proof := /-- The shifted polynomial-exponential sequence is summable by \cref{lem:dyadic-tail-exponential-shifted-poly-exp-summable}, and every term is non-negative, so the standard comparison of a finite subsum with the corresponding infinite sum applies. -/)
  (title := /-- Finite shifted subsums are bounded by the total sum -/)
  (latexEnv := "lemma")]
lemma dyadic_tail_exponential_finite_sum_le_shifted_tsum (m : ℕ) (s : Finset ℕ) :
    ∑ n ∈ s, (((n : ℝ) + 1) ^ m) * Real.exp (-(n : ℝ)) ≤
      ∑' n : ℕ, (((n : ℝ) + 1) ^ m) * Real.exp (-(n : ℝ)) := by
  exact (dyadic_tail_exponential_shifted_poly_exp_summable m).sum_le_tsum s (by
    intro n hn
    positivity)

@[blueprint "lem:dyadic-tail-exponential-initial-block-sum-bound"
  (statement := /-- If every element of a finite set of natural numbers is at most $M$, then the sum of $(k+1)^\eta$ over the set is at most $(M+1)(M+1)^\eta$ for every $\eta\ge0$. -/)
  (proof := /-- Each summand is at most $(M+1)^\eta$ by monotonicity of $t\mapsto t^\eta$ on non-negative bases, and the set has at most $M+1$ elements. -/)
  (title := /-- Initial block polynomial sum bound -/)
  (latexEnv := "lemma")]
lemma dyadic_tail_exponential_initial_block_sum_bound (η : ℝ) (hη : 0 ≤ η)
    (M : ℕ) (s : Finset ℕ) (hs : ∀ k ∈ s, k ≤ M) :
    ∑ k ∈ s, (((k : ℝ) + 1) ^ η) ≤ ((M : ℝ) + 1) * (((M : ℝ) + 1) ^ η) := by
  have hle_const : ∀ k ∈ s, (((k : ℝ) + 1) ^ η) ≤ (((M : ℝ) + 1) ^ η) := by
    intro k hk
    have hkM_nat : k + 1 ≤ M + 1 := Nat.succ_le_succ (hs k hk)
    have hkM : (k : ℝ) + 1 ≤ (M : ℝ) + 1 := by
      exact_mod_cast hkM_nat
    exact Real.rpow_le_rpow (by positivity) hkM hη
  have hsum := Finset.sum_le_card_nsmul s (fun k : ℕ => (((k : ℝ) + 1) ^ η))
    (((M : ℝ) + 1) ^ η) hle_const
  have hcard_nat : s.card ≤ M + 1 := by
    have hcard_range : s.card ≤ (Finset.range (M + 1)).card := Finset.card_le_card (by
      intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hs k hk)))
    rw [Finset.card_range] at hcard_range
    exact hcard_range
  have hcard : (s.card : ℝ) ≤ (M : ℝ) + 1 := by
    exact_mod_cast hcard_nat
  have hconst_nonneg : 0 ≤ (((M : ℝ) + 1) ^ η) := by
    positivity
  calc
    ∑ k ∈ s, (((k : ℝ) + 1) ^ η) ≤ (s.card : ℝ) * (((M : ℝ) + 1) ^ η) := by
      simpa [nsmul_eq_mul] using hsum
    _ ≤ ((M : ℝ) + 1) * (((M : ℝ) + 1) ^ η) := by
      exact mul_le_mul_of_nonneg_right hcard hconst_nonneg

@[blueprint "lem:dyadic-tail-exponential-tail-block-sum-bound"
  (statement := /-- If every element of a finite set of natural numbers is strictly larger than $M$, then the finite tail sum of $(k+1)^m e^{-k}$ is bounded by $(M+2)^m e^{-M}$ times the full shifted series $\sum_{n\ge0}(n+1)^m e^{-n}$. -/)
  (proof := /-- Reindex each $k>M$ as $k=M+1+n$. Then $k+1\le (M+2)(n+1)$ and $e^{-k}\le e^{-M}e^{-n}$. Summing these pointwise inequalities and applying \cref{lem:dyadic-tail-exponential-finite-sum-le-shifted-tsum} gives the bound. -/)
  (title := /-- Exponential tail block bound -/)
  (latexEnv := "lemma")]
lemma dyadic_tail_exponential_tail_block_sum_bound (m M : ℕ) (s : Finset ℕ)
    (hs : ∀ k ∈ s, M < k) :
    ∑ k ∈ s, (((k : ℝ) + 1) ^ m) * Real.exp (-(k : ℝ)) ≤
      (((M : ℝ) + 2) ^ m) * Real.exp (-(M : ℝ)) *
        (∑' n : ℕ, (((n : ℝ) + 1) ^ m) * Real.exp (-(n : ℝ))) := by
  let e : ℕ → ℕ := fun k => k - (M + 1)
  let a : ℕ → ℝ := fun n => (((n : ℝ) + 1) ^ m) * Real.exp (-(n : ℝ))
  let A : ℝ := (((M : ℝ) + 2) ^ m) * Real.exp (-(M : ℝ))
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    positivity
  have hpoint : ∀ k ∈ s, (((k : ℝ) + 1) ^ m) * Real.exp (-(k : ℝ)) ≤ A * a (e k) := by
    intro k hk
    have hk_ge : M + 1 ≤ k := Nat.succ_le_iff.mpr (hs k hk)
    have hk_eq : k = M + 1 + e k := by
      dsimp [e]
      omega
    have hk_real : (k : ℝ) = (M : ℝ) + 1 + (e k : ℝ) := by
      exact_mod_cast hk_eq
    have hbase_nonneg : 0 ≤ (k : ℝ) + 1 := by positivity
    have hbase_le : (k : ℝ) + 1 ≤ ((M : ℝ) + 2) * ((e k : ℝ) + 1) := by
      rw [hk_real]
      nlinarith [mul_nonneg (Nat.cast_nonneg M : 0 ≤ (M : ℝ))
        (Nat.cast_nonneg (e k) : 0 ≤ (e k : ℝ))]
    have hpow_le : (((k : ℝ) + 1) ^ m) ≤ (((M : ℝ) + 2) * ((e k : ℝ) + 1)) ^ m := by
      exact pow_le_pow_left₀ hbase_nonneg hbase_le m
    have hexp_le : Real.exp (-(k : ℝ)) ≤ Real.exp (-(M : ℝ)) * Real.exp (-(e k : ℝ)) := by
      calc
        Real.exp (-(k : ℝ)) ≤ Real.exp (-(M : ℝ) + -(e k : ℝ)) := by
          apply Real.exp_le_exp_of_le
          rw [hk_real]
          ring_nf
          norm_num
        _ = Real.exp (-(M : ℝ)) * Real.exp (-(e k : ℝ)) := by
          rw [Real.exp_add]
    calc
      (((k : ℝ) + 1) ^ m) * Real.exp (-(k : ℝ))
          ≤ ((((M : ℝ) + 2) * ((e k : ℝ) + 1)) ^ m) * Real.exp (-(k : ℝ)) := by
            exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
      _ ≤ ((((M : ℝ) + 2) * ((e k : ℝ) + 1)) ^ m) *
            (Real.exp (-(M : ℝ)) * Real.exp (-(e k : ℝ))) := by
            exact mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (by positivity) m)
      _ = A * a (e k) := by
            dsimp [A, a]
            rw [mul_pow]
            ac_rfl
  have hsum_point :
      ∑ k ∈ s, (((k : ℝ) + 1) ^ m) * Real.exp (-(k : ℝ)) ≤
        ∑ k ∈ s, A * a (e k) := by
    exact Finset.sum_le_sum hpoint
  have hinj : ∀ x ∈ s, ∀ y ∈ s, e x = e y → x = y := by
    intro x hx y hy hxy
    dsimp [e] at hxy
    have hx_ge : M + 1 ≤ x := Nat.succ_le_iff.mpr (hs x hx)
    have hy_ge : M + 1 ≤ y := Nat.succ_le_iff.mpr (hs y hy)
    omega
  have himage : ∑ n ∈ s.image e, a n = ∑ k ∈ s, a (e k) := by
    exact (Finset.sum_image (s := s) (g := e) (f := a) hinj)
  have hfinite_le : ∑ k ∈ s, a (e k) ≤ ∑' n : ℕ, a n := by
    rw [← himage]
    exact dyadic_tail_exponential_finite_sum_le_shifted_tsum m (s.image e)
  calc
    ∑ k ∈ s, (((k : ℝ) + 1) ^ m) * Real.exp (-(k : ℝ))
        ≤ ∑ k ∈ s, A * a (e k) := hsum_point
    _ = A * ∑ k ∈ s, a (e k) := by
        rw [Finset.mul_sum]
    _ ≤ A * (∑' n : ℕ, a n) := by
        exact mul_le_mul_of_nonneg_left hfinite_le hA_nonneg
    _ = (((M : ℝ) + 2) ^ m) * Real.exp (-(M : ℝ)) *
        (∑' n : ℕ, (((n : ℝ) + 1) ^ m) * Real.exp (-(n : ℝ))) := by
        rfl

@[blueprint "lem:dyadic-tail-exponential-initial-scale-bound"
  (statement := /-- If $0\le\eta$, $1\le L$, and $M+1\le 2L$, then $(M+1)(M+1)^\eta\le 2\,2^\eta L^{1+\eta}$. -/)
  (proof := /-- Monotonicity gives $(M+1)^\eta\le (2L)^\eta$. The identity $(2L)^\eta=2^\eta L^\eta$ and the rule $L^{1+\eta}=L L^\eta$ convert the resulting product to the claimed scale. -/)
  (title := /-- Initial block logarithmic scale bound -/)
  (latexEnv := "lemma")]
lemma dyadic_tail_exponential_initial_scale_bound (η L : ℝ) (hη : 0 ≤ η)
    (hL : 1 ≤ L) (M : ℕ) (hM : (M : ℝ) + 1 ≤ 2 * L) :
    ((M : ℝ) + 1) * (((M : ℝ) + 1) ^ η) ≤
      ((2 : ℝ) * (2 : ℝ) ^ η) * (L ^ (1 + η)) := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hM_nonneg : 0 ≤ (M : ℝ) + 1 := by positivity
  have h2L_nonneg : 0 ≤ 2 * L := by positivity
  have hpow : (((M : ℝ) + 1) ^ η) ≤ (2 * L) ^ η := by
    exact Real.rpow_le_rpow hM_nonneg hM hη
  have hmul : ((M : ℝ) + 1) * (((M : ℝ) + 1) ^ η) ≤ (2 * L) * ((2 * L) ^ η) := by
    exact mul_le_mul hM hpow (by positivity) h2L_nonneg
  calc
    ((M : ℝ) + 1) * (((M : ℝ) + 1) ^ η) ≤ (2 * L) * ((2 * L) ^ η) := hmul
    _ = ((2 : ℝ) * (2 : ℝ) ^ η) * (L ^ (1 + η)) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ)) (le_of_lt hL_pos)]
      rw [Real.rpow_add hL_pos 1 η]
      norm_num [Real.rpow_one]
      ring_nf

@[blueprint "lem:dyadic-tail-exponential-tail-scale-bound"
  (statement := /-- Let $m=\lceil\eta\rceil$. If $1\le L$, $0<X$, $0\le B$, $M+2\le 3L$, and $e^{-M}\le e/X$, then $(M+2)^m e^{-M}B$ is bounded by $e3^m(B+1)L^{1+\eta}/X$. -/)
  (proof := /-- The inequalities $(M+2)^m\le (3L)^m=3^mL^m$, $B\le B+1$, and $m\le 1+\eta$ reduce the claim to monotonicity of multiplication by non-negative factors. -/)
  (title := /-- Tail block logarithmic scale bound -/)
  (latexEnv := "lemma")]
lemma dyadic_tail_exponential_tail_scale_bound (η L X B : ℝ) (hη : 0 ≤ η)
    (hL : 1 ≤ L) (hX : 0 < X) (hB : 0 ≤ B) (m M : ℕ)
    (hm : m = ⌈η⌉₊) (hM : (M : ℝ) + 2 ≤ 3 * L)
    (hexpM : Real.exp (-(M : ℝ)) ≤ Real.exp 1 / X) :
    (((M : ℝ) + 2) ^ m) * Real.exp (-(M : ℝ)) * B ≤
      (Real.exp 1 * (3 : ℝ) ^ m * (B + 1)) * (L ^ (1 + η)) / X := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hM2_nonneg : 0 ≤ (M : ℝ) + 2 := by positivity
  have h3L_nonneg : 0 ≤ 3 * L := by positivity
  have hpowM : (((M : ℝ) + 2) ^ m) ≤ (3 * L) ^ m := by
    exact pow_le_pow_left₀ hM2_nonneg hM m
  have hpowM' : (((M : ℝ) + 2) ^ m) ≤ (3 : ℝ) ^ m * L ^ m := by
    calc
      (((M : ℝ) + 2) ^ m) ≤ (3 * L) ^ m := hpowM
      _ = (3 : ℝ) ^ m * L ^ m := by rw [mul_pow]
  have hm_le : (m : ℝ) ≤ 1 + η := by
    rw [hm]
    have hceil := Nat.ceil_lt_add_one hη
    linarith
  have hLpow : L ^ m ≤ L ^ (1 + η) := by
    calc
      L ^ m = L ^ (m : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ L ^ (1 + η) := by
        exact Real.rpow_le_rpow_of_exponent_le hL hm_le
  have hB_le : B ≤ B + 1 := by linarith
  have hpow3_nonneg : 0 ≤ (3 : ℝ) ^ m := by positivity
  have hLm_nonneg : 0 ≤ L ^ m := by positivity
  have hLeta_nonneg : 0 ≤ L ^ (1 + η) := by positivity
  have hexp_div_nonneg : 0 ≤ Real.exp 1 / X := by positivity
  calc
    (((M : ℝ) + 2) ^ m) * Real.exp (-(M : ℝ)) * B
        ≤ ((3 : ℝ) ^ m * L ^ m) * Real.exp (-(M : ℝ)) * B := by
          have hstep : (((M : ℝ) + 2) ^ m) * Real.exp (-(M : ℝ)) ≤
              ((3 : ℝ) ^ m * L ^ m) * Real.exp (-(M : ℝ)) := by
            exact mul_le_mul_of_nonneg_right hpowM' (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_right hstep hB
    _ ≤ ((3 : ℝ) ^ m * L ^ m) * (Real.exp 1 / X) * B := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexpM (mul_nonneg hpow3_nonneg hLm_nonneg)) hB
    _ ≤ ((3 : ℝ) ^ m * L ^ m) * (Real.exp 1 / X) * (B + 1) := by
          exact mul_le_mul_of_nonneg_left hB_le
            (mul_nonneg (mul_nonneg hpow3_nonneg hLm_nonneg) hexp_div_nonneg)
    _ ≤ ((3 : ℝ) ^ m * L ^ (1 + η)) * (Real.exp 1 / X) * (B + 1) := by
          have hstep : ((3 : ℝ) ^ m * L ^ m) * (Real.exp 1 / X) ≤
              ((3 : ℝ) ^ m * L ^ (1 + η)) * (Real.exp 1 / X) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hLpow hpow3_nonneg) hexp_div_nonneg
          exact mul_le_mul_of_nonneg_right hstep (by linarith)
    _ = (Real.exp 1 * (3 : ℝ) ^ m * (B + 1)) * (L ^ (1 + η)) / X := by
          field_simp [hX.ne']

@[blueprint "lem:dyadic-tail-exponential-bound"
  (statement := /-- For every real number $\eta\ge 0$ there is a constant $C>0$, depending only on $\eta$, such that the following holds. For all functions $x,y:\mathbb N\to\mathbb R$ and all natural numbers $Q,R$ with $1\le Q\le R$, assume that $x$ is non-decreasing on $\mathbb N$ and that, for every $k\in[Q,R]$, one has $x_k>0$, $y_k\ge 0$, $y_k\le (k+1)^\eta$, and $e^k\le x_k$. Then $\sum_{k=Q}^R y_k/x_k\le C(\log x_Q)^{1+\eta}/x_Q$. -/)
  (proof := /-- Put $m=\lceil\eta\rceil$ and $B=\sum_{n\ge0}(n+1)^m e^{-n}$, and choose $C=2\,2^\eta+e3^m(B+1)$. For fixed admissible $x,y,Q,R$, set $L=\log x_Q$ and $M=\lfloor L\rfloor$. Since $e^Q\le x_Q$ and $Q\ge1$, one has $L\ge1$, $e^L=x_Q$, $M+1\le2L$, $M+2\le3L$, and $e^{-M}\le e/x_Q$. Split the finite interval into the indices $k\le M$ and $k>M$. On the first part, monotonicity gives $x_Q\le x_k$, so \cref{lem:dyadic-tail-exponential-initial-block-sum-bound} and \cref{lem:dyadic-tail-exponential-initial-scale-bound} bound the contribution by $2\,2^\eta L^{1+\eta}/x_Q$. On the second part, the exponential lower bound gives $x_k\ge e^k$, and \cref{lem:dyadic-tail-exponential-rpow-le-ceil} replaces $(k+1)^\eta$ by $(k+1)^m$. Then \cref{lem:dyadic-tail-exponential-tail-block-sum-bound} and \cref{lem:dyadic-tail-exponential-tail-scale-bound} bound the tail by $e3^m(B+1)L^{1+\eta}/x_Q$. Adding the two estimates gives the claimed inequality. -/)
  (title := /-- Exponential dyadic tail estimate -/)
  (latexEnv := "lemma")]
lemma dyadic_tail_exponential_bound (η : ℝ)
    (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x y : ℕ → ℝ) (Q R : ℕ),
        1 ≤ Q →
        Q ≤ R →
        Monotone x →
        (∀ k : ℕ, Q ≤ k → k ≤ R → 0 < x k) →
        (∀ k : ℕ, Q ≤ k → k ≤ R → 0 ≤ y k) →
        (∀ k : ℕ, Q ≤ k → k ≤ R → y k ≤ ((k : ℝ) + 1) ^ η) →
        (∀ k : ℕ, Q ≤ k → k ≤ R → Real.exp (k : ℝ) ≤ x k) →
        ∑ k ∈ Finset.Icc Q R, y k / x k ≤
          C * ((Real.log (x Q)) ^ (1 + η)) / x Q := by
  classical
  let m : ℕ := ⌈η⌉₊
  let B : ℝ := ∑' n : ℕ, (((n : ℝ) + 1) ^ m) * Real.exp (-(n : ℝ))
  let C : ℝ := (2 : ℝ) * (2 : ℝ) ^ η + Real.exp 1 * (3 : ℝ) ^ m * (B + 1)
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    exact tsum_nonneg fun n => by positivity
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC_pos, ?_⟩
  intro x y Q R hQ hQR hx_mono hx_pos hy_nonneg hy_bound hx_exp
  let L : ℝ := Real.log (x Q)
  let M : ℕ := ⌊L⌋₊
  let s : Finset ℕ := Finset.Icc Q R
  let s₀ : Finset ℕ := s.filter (fun k : ℕ => k ≤ M)
  let s₁ : Finset ℕ := s.filter (fun k : ℕ => ¬ k ≤ M)
  have hxQ_pos : 0 < x Q := hx_pos Q (le_rfl) hQR
  have hxQ_exp : Real.exp L = x Q := by
    dsimp [L]
    rw [Real.exp_log hxQ_pos]
  have hL_ge_Q : (Q : ℝ) ≤ L := by
    have hlog := Real.log_le_log (Real.exp_pos (Q : ℝ)) (hx_exp Q (le_rfl) hQR)
    simpa [L] using hlog
  have hL_ge_one : (1 : ℝ) ≤ L := by
    have hQ_real : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    exact le_trans hQ_real hL_ge_Q
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge_one
  have hM_le_L : (M : ℝ) ≤ L := by
    dsimp [M]
    exact Nat.floor_le (le_of_lt hL_pos)
  have hL_lt_M1 : L < (M : ℝ) + 1 := by
    dsimp [M]
    exact Nat.lt_floor_add_one L
  have hM1_le_twoL : (M : ℝ) + 1 ≤ 2 * L := by
    nlinarith
  have hM2_le_threeL : (M : ℝ) + 2 ≤ 3 * L := by
    nlinarith
  have hexpM_le : Real.exp (-(M : ℝ)) ≤ Real.exp 1 / x Q := by
    have harg : -(M : ℝ) ≤ 1 - L := by linarith
    calc
      Real.exp (-(M : ℝ)) ≤ Real.exp (1 - L) := by
        exact Real.exp_le_exp_of_le harg
      _ = Real.exp 1 / x Q := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, hxQ_exp, div_eq_mul_inv]
  have hsplit :
      ∑ k ∈ s, y k / x k = ∑ k ∈ s₀, y k / x k + ∑ k ∈ s₁, y k / x k := by
    dsimp [s₀, s₁]
    symm
    exact Finset.sum_filter_add_sum_filter_not s (fun k : ℕ => k ≤ M) (fun k : ℕ => y k / x k)
  have hsum_initial_raw :
      ∑ k ∈ s₀, y k / x k ≤ (∑ k ∈ s₀, (((k : ℝ) + 1) ^ η)) / x Q := by
    calc
      ∑ k ∈ s₀, y k / x k ≤ ∑ k ∈ s₀, (((k : ℝ) + 1) ^ η) / x Q := by
        apply Finset.sum_le_sum
        intro k hk
        have hk_s : k ∈ s := (Finset.mem_filter.mp hk).1
        have hk_bounds : Q ≤ k ∧ k ≤ R := by
          simpa [s] using (Finset.mem_Icc.mp hk_s)
        have hyk_nonneg : 0 ≤ y k := hy_nonneg k hk_bounds.1 hk_bounds.2
        have hyk_bound : y k ≤ ((k : ℝ) + 1) ^ η := hy_bound k hk_bounds.1 hk_bounds.2
        have hxQ_le_xk : x Q ≤ x k := hx_mono hk_bounds.1
        calc
          y k / x k ≤ y k / x Q := by
            exact div_le_div_of_nonneg_left hyk_nonneg hxQ_pos hxQ_le_xk
          _ ≤ (((k : ℝ) + 1) ^ η) / x Q := by
            exact div_le_div_of_nonneg_right hyk_bound (le_of_lt hxQ_pos)
      _ = (∑ k ∈ s₀, (((k : ℝ) + 1) ^ η)) / x Q := by
        rw [← Finset.sum_div]
  have hsum_initial :
      ∑ k ∈ s₀, y k / x k ≤
        (((2 : ℝ) * (2 : ℝ) ^ η) * (L ^ (1 + η))) / x Q := by
    have hblock : ∑ k ∈ s₀, (((k : ℝ) + 1) ^ η) ≤
        ((M : ℝ) + 1) * (((M : ℝ) + 1) ^ η) := by
      exact dyadic_tail_exponential_initial_block_sum_bound η hη M s₀ (by
        intro k hk
        exact (Finset.mem_filter.mp hk).2)
    have hscale : ((M : ℝ) + 1) * (((M : ℝ) + 1) ^ η) ≤
        ((2 : ℝ) * (2 : ℝ) ^ η) * (L ^ (1 + η)) :=
      dyadic_tail_exponential_initial_scale_bound η L hη hL_ge_one M hM1_le_twoL
    exact le_trans hsum_initial_raw
      (div_le_div_of_nonneg_right (le_trans hblock hscale) (le_of_lt hxQ_pos))
  have hsum_tail_raw :
      ∑ k ∈ s₁, y k / x k ≤ ∑ k ∈ s₁, (((k : ℝ) + 1) ^ m) * Real.exp (-(k : ℝ)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk_s : k ∈ s := (Finset.mem_filter.mp hk).1
    have hk_bounds : Q ≤ k ∧ k ≤ R := by
      simpa [s] using (Finset.mem_Icc.mp hk_s)
    have hyk_nonneg : 0 ≤ y k := hy_nonneg k hk_bounds.1 hk_bounds.2
    have hyk_bound : y k ≤ ((k : ℝ) + 1) ^ η := hy_bound k hk_bounds.1 hk_bounds.2
    have hden_exp : Real.exp (k : ℝ) ≤ x k := hx_exp k hk_bounds.1 hk_bounds.2
    have hceil : ((k : ℝ) + 1) ^ η ≤ ((k : ℝ) + 1) ^ m := by
      dsimp [m]
      exact dyadic_tail_exponential_rpow_le_ceil η ((k : ℝ) + 1) (by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    calc
      y k / x k ≤ y k / Real.exp (k : ℝ) := by
        exact div_le_div_of_nonneg_left hyk_nonneg (Real.exp_pos _) hden_exp
      _ ≤ (((k : ℝ) + 1) ^ η) / Real.exp (k : ℝ) := by
        exact div_le_div_of_nonneg_right hyk_bound (le_of_lt (Real.exp_pos _))
      _ ≤ (((k : ℝ) + 1) ^ m) / Real.exp (k : ℝ) := by
        exact div_le_div_of_nonneg_right hceil (le_of_lt (Real.exp_pos _))
      _ = (((k : ℝ) + 1) ^ m) * Real.exp (-(k : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]
  have htail_gt : ∀ k ∈ s₁, M < k := by
    intro k hk
    have hk_not : ¬ k ≤ M := (Finset.mem_filter.mp hk).2
    omega
  have htail_block :
      ∑ k ∈ s₁, (((k : ℝ) + 1) ^ m) * Real.exp (-(k : ℝ)) ≤
        (((M : ℝ) + 2) ^ m) * Real.exp (-(M : ℝ)) * B := by
    simpa [B] using dyadic_tail_exponential_tail_block_sum_bound m M s₁ htail_gt
  have htail_scale :
      (((M : ℝ) + 2) ^ m) * Real.exp (-(M : ℝ)) * B ≤
        (Real.exp 1 * (3 : ℝ) ^ m * (B + 1)) * (L ^ (1 + η)) / x Q := by
    exact dyadic_tail_exponential_tail_scale_bound η L (x Q) B hη hL_ge_one hxQ_pos
      hB_nonneg m M rfl hM2_le_threeL hexpM_le
  have hsum_tail :
      ∑ k ∈ s₁, y k / x k ≤
        (Real.exp 1 * (3 : ℝ) ^ m * (B + 1)) * (L ^ (1 + η)) / x Q :=
    le_trans hsum_tail_raw (le_trans htail_block htail_scale)
  have hfinal :
      ∑ k ∈ s, y k / x k ≤ C * (L ^ (1 + η)) / x Q := by
    calc
      ∑ k ∈ s, y k / x k
          = ∑ k ∈ s₀, y k / x k + ∑ k ∈ s₁, y k / x k := hsplit
      _ ≤ (((2 : ℝ) * (2 : ℝ) ^ η) * (L ^ (1 + η))) / x Q +
            (Real.exp 1 * (3 : ℝ) ^ m * (B + 1)) * (L ^ (1 + η)) / x Q := by
          exact add_le_add hsum_initial hsum_tail
      _ = C * (L ^ (1 + η)) / x Q := by
          dsimp [C]
          ring
  simpa [s, L] using hfinal

@[blueprint "lem:borel-peak-indices-infinite"
  (statement := /-- Let $\mu,\delta:\mathbb N\to\mathbb R$. Assume that $\delta_n>0$ for every $n$, that $\sum_{n=0}^{\infty}\delta_n$ converges, and that for every $M\in\mathbb R$ the inequality $M\le\mu_n$ holds for arbitrarily large $n$. Then for arbitrarily large $m$ one has $\mu_{m+1}>(1+\delta_m)\mu_k$ for every $k\le m$. -/)
  (proof := /-- Suppose that the peak property fails eventually. By \cref{def:is-peak-for}, there is an index $N$ such that for every $m\ge N$ one can choose $k\le m$ with $\mu_{m+1}\le (1+\delta_m)\mu_k$. Put $C=1+\sum_{i=0}^{N}|\mu_i|$ and $Q_n=\prod_{i<n}(1+\delta_i)$. Since each $\delta_i$ is positive, $Q_n\ge 1$ and $Q_n$ is non-decreasing. A strong induction gives $\mu_n\le C Q_n$ for all $n$: the case $n\le N$ follows from the definition of $C$, while for $n>N$ the preceding choice with $m=n-1$ and the induction hypothesis give $\mu_n\le (1+\delta_m) C Q_m=CQ_n$. Summability of $\delta$ implies convergence, hence boundedness, of the partial products $Q_n$. Thus there is $P$ with $\mu_n\le CP$ for every $n$, contradicting the hypothesis applied to $CP+1$. -/)
  (title := /-- Borel peak selection -/)
  (latexEnv := "lemma")]
lemma borel_peak_indices_infinite (μ δ : ℕ → ℝ)
    (hδ_pos : ∀ n : ℕ, 0 < δ n)
    (hδ_sum : Summable δ)
    (hμ : ∀ M : ℝ, Filter.Frequently (fun n : ℕ => M ≤ μ n) atTop) :
    Filter.Frequently (fun m : ℕ => is_peak_for μ δ m) atTop := by
  classical
  by_contra hfreq
  have hnot_eventually : ∀ᶠ m : ℕ in atTop, ¬ is_peak_for μ δ m := by
    simpa [Filter.not_frequently] using hfreq
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hnot_eventually
  let C : ℝ := 1 + ∑ i ∈ Finset.range (N + 1), |μ i|
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  let f : ℕ → ℝ := fun i => 1 + δ i
  have hf_one : ∀ i : ℕ, 1 ≤ f i := by
    intro i
    dsimp [f]
    linarith [hδ_pos i]
  have hf_nonneg : ∀ i : ℕ, 0 ≤ f i := by
    intro i
    exact le_trans zero_le_one (hf_one i)
  have hmult : Multipliable f := by
    dsimp [f]
    exact Real.multipliable_one_add_of_summable hδ_sum
  let Q : ℕ → ℝ := fun n => ∏ i ∈ Finset.range n, f i
  have hQ_ge_one : ∀ n : ℕ, 1 ≤ Q n := by
    intro n
    dsimp [Q]
    exact Finset.one_le_prod (Finset.range n) (fun i => hf_one i)
  have hQ_succ : ∀ n : ℕ, Q n ≤ Q (n + 1) := by
    intro n
    dsimp [Q]
    rw [Finset.prod_range_succ]
    exact le_mul_of_one_le_right (le_trans zero_le_one (hQ_ge_one n)) (hf_one n)
  have hQ_mono : Monotone Q := monotone_nat_of_le_succ hQ_succ
  have h_initial : ∀ {n : ℕ}, n ≤ N → μ n ≤ C := by
    intro n hn
    have hmem : n ∈ Finset.range (N + 1) := by
      simpa [Nat.lt_succ_iff] using hn
    have hsingle : |μ n| ≤ ∑ i ∈ Finset.range (N + 1), |μ i| := by
      exact Finset.single_le_sum (fun i _ => abs_nonneg (μ i)) hmem
    calc
      μ n ≤ |μ n| := le_abs_self (μ n)
      _ ≤ ∑ i ∈ Finset.range (N + 1), |μ i| := hsingle
      _ ≤ C := by
        dsimp [C]
        linarith
  have hC_le_CQ : ∀ n : ℕ, C ≤ C * Q n := by
    intro n
    calc
      C = C * 1 := by ring
      _ ≤ C * Q n := mul_le_mul_of_nonneg_left (hQ_ge_one n) hC_nonneg
  have hbound_prod : ∀ n : ℕ, μ n ≤ C * Q n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : n ≤ N
        · exact le_trans (h_initial hn) (hC_le_CQ n)
        · have hNlt : N < n := Nat.lt_of_not_ge hn
          have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le N) hNlt
          let m : ℕ := n.pred
          have hm_succ : m + 1 = n := Nat.succ_pred_eq_of_pos hn_pos
          have hm_lt_n : m < n := Nat.pred_lt_self hn_pos
          have hNm : N ≤ m := by
            exact Nat.le_pred_of_lt hNlt
          have hnotpeak := hN m hNm
          rw [is_peak_for] at hnotpeak
          push_neg at hnotpeak
          obtain ⟨k, hk_le_m, hk_step⟩ := hnotpeak
          have hk_lt_n : k < n := lt_of_le_of_lt hk_le_m hm_lt_n
          have hk_bound : μ k ≤ C * Q m := by
            exact le_trans (ih k hk_lt_n) (mul_le_mul_of_nonneg_left (hQ_mono hk_le_m) hC_nonneg)
          have hstep : μ n ≤ f m * μ k := by
            simpa [f, hm_succ] using hk_step
          calc
            μ n ≤ f m * μ k := hstep
            _ ≤ f m * (C * Q m) := mul_le_mul_of_nonneg_left hk_bound (hf_nonneg m)
            _ = C * Q n := by
              dsimp [Q]
              rw [← hm_succ, Finset.prod_range_succ]
              ring
  obtain ⟨P, hP⟩ : BddAbove (Set.range Q) := hmult.tendsto_prod_tprod_nat.bddAbove_range
  have hQ_le_P : ∀ n : ℕ, Q n ≤ P := by
    intro n
    exact hP (Set.mem_range_self n)
  have hbound : ∀ n : ℕ, μ n ≤ C * P := by
    intro n
    exact le_trans (hbound_prod n) (mul_le_mul_of_nonneg_left (hQ_le_P n) hC_nonneg)
  obtain ⟨n, _, hn⟩ := (hμ (C * P + 1)).forall_exists_of_atTop 0
  have hn_bound := hbound n
  linarith

@[blueprint "lem:weighted-local-peak-bound"
  (statement := /-- Let $d\ge 1$, let $w:\mathbb N\to\mathbb N$, and let $W$ be the maximum of $w_0,\ldots,w_{d-1}$, with $w_{d-1}\ge 1$. Let $c>1$ satisfy $(c-1)\sum_{j=0}^{d-1}w_jc^j-Wc^{d-1}=0$, and let $a_n$ be a positive sequence of natural numbers. Suppose $P\le Q$, $N+d=Q+2$, and for every $P\le k\le Q$ one has $(1+\delta_Q)\log(a_k)/c^k<\log(a_{Q+1})/c^{Q+1}$, where $\delta_Q=1/(Q+1)^2$. Then
  \[
    \frac{(a_P\cdots a_Q)^W}{\prod_{j=0}^{d-1}a_{N+j}^{w_j}}
      \le a_{Q+1}^{-1/((Q+1)^2+1)}.
  \] -/)
  (proof := /-- By \cref{def:positive-nat-seq}, all factors in the quotient are positive, so it is enough to prove the corresponding logarithmic inequality. Write $\mu_n=\log(a_n)/c^n$ as in \cref{def:root-scaled-log} and $\delta_Q=1/(Q+1)^2$ as in \cref{def:delta-sequence}. The peak hypothesis gives $\mu_k\le \mu_{Q+1}/(1+\delta_Q)$ for every $P\le k\le Q$. After expanding the denominator from \cref{def:weighted-window-product}, split into the cases $P\le N$ and $N<P$. In the first case, split the numerator at $N$; in the second, discard the nonnegative denominator factors before $P$ and combine the overlapping factors. The combined coefficients are bounded by
  \[
    W\sum_{i=P}^{N-1} c^i+\sum_{j<d-1}(W-w_j)c^{N+j}
      \le w_{d-1}c^{Q+1},
  \]
  with the evident tail version in the case $N<P$. This coefficient bound follows from \cref{def:is-weight-maximum} and the identity
  \[
    {W\over c-1}+\sum_{j<d-1}(W-w_j)c^j=w_{d-1}c^{d-1},
  \]
  which is exactly the root equation in \cref{def:weighted-root-polynomial-value} together with the finite geometric-sum formula. Hence the logarithm of the quotient is at most $-w_{d-1}\delta_Q(1+\delta_Q)^{-1}c^{Q+1}\mu_{Q+1}$, which is at most $-((Q+1)^2+1)^{-1}\log(a_{Q+1})$ because $w_{d-1}\ge 1$. Exponentiating gives the claimed inequality. -/)
  (title := /-- Local peak inequality -/)
  (latexEnv := "lemma")]
lemma weighted_local_peak_bound (d : ℕ) (w : ℕ → ℕ) (W : ℕ) (c : ℝ)
    (a : ℕ → ℕ) (P Q N : ℕ)
    (hd : 0 < d)
    (hPQ : P ≤ Q)
    (hN : N + d = Q + 2)
    (hW : is_weight_maximum d w W)
    (hwlast : 1 ≤ w (d - 1))
    (hc : 1 < c)
    (hroot : weighted_root_polynomial_value d w W c = 0)
    (ha_pos : positive_nat_seq a)
    (hpeak : ∀ k : ℕ, P ≤ k → k ≤ Q →
      (1 + delta_sequence Q) * root_scaled_log a c k < root_scaled_log a c (Q + 1)) :
    ((∏ k ∈ Finset.range (Q + 1 - P), (a (P + k) : ℝ)) ^ W) /
        (weighted_window_product d w a N : ℝ) ≤
      ((a (Q + 1) : ℝ) ^ (-(1 : ℝ) / ((((Q : ℝ) + 1) ^ 2) + 1))) := by
  have hnum_pos : 0 < (∏ k ∈ Finset.range (Q + 1 - P), (a (P + k) : ℝ)) := by
    apply Finset.prod_pos
    intro k hk
    exact_mod_cast ha_pos (P + k)
  have hden_pos_nat : 0 < weighted_window_product d w a N := by
    unfold weighted_window_product
    apply Finset.prod_pos
    intro j hj
    exact pow_pos (ha_pos (N + j)) (w j)
  have hden_pos : 0 < (weighted_window_product d w a N : ℝ) := by
    exact_mod_cast hden_pos_nat
  have hleft : 0 < ((∏ k ∈ Finset.range (Q + 1 - P), (a (P + k) : ℝ)) ^ W) /
      (weighted_window_product d w a N : ℝ) := by
    exact div_pos (pow_pos hnum_pos W) hden_pos
  have hright : 0 < (a (Q + 1) : ℝ) := by
    exact_mod_cast ha_pos (Q + 1)
  refine (Real.le_rpow_iff_log_le hleft hright).mpr ?hlog
  · rw [Real.log_div (pow_ne_zero W (ne_of_gt hnum_pos)) (ne_of_gt hden_pos)]
    rw [Real.log_pow]
    rw [Real.log_prod (by
      intro k hk
      exact ne_of_gt (by exact_mod_cast ha_pos (P + k) : (0 : ℝ) < a (P + k)))]
    simp only [weighted_window_product, Nat.cast_prod, Nat.cast_pow]
    rw [Real.log_prod (by
      intro j hj
      exact pow_ne_zero (w j) (ne_of_gt (by exact_mod_cast ha_pos (N + j) : (0 : ℝ) < a (N + j))))]
    simp_rw [Real.log_pow]
    have hcpos : 0 < c := by linarith
    have hdelta_nonneg : 0 ≤ delta_sequence Q := by
      unfold delta_sequence
      positivity
    have hone_delta_pos : 0 < 1 + delta_sequence Q := by positivity
    have hscaled_log_nonneg : ∀ n : ℕ, 0 ≤ root_scaled_log a c n := by
      intro n
      unfold root_scaled_log
      have hlog_nonneg : 0 ≤ Real.log (a n : ℝ) := by
        apply Real.log_nonneg
        exact_mod_cast Nat.succ_le_of_lt (ha_pos n)
      positivity
    have hpeak_le : ∀ k : ℕ, P ≤ k → k ≤ Q →
        root_scaled_log a c k ≤ root_scaled_log a c (Q + 1) / (1 + delta_sequence Q) := by
      intro k hkP hkQ
      have hk := hpeak k hkP hkQ
      exact le_of_lt ((lt_div_iff₀' hone_delta_pos).mpr hk)
    have hlog_scaled : ∀ n : ℕ, Real.log (a n : ℝ) = c ^ n * root_scaled_log a c n := by
      intro n
      unfold root_scaled_log
      field_simp [ne_of_gt (pow_pos hcpos n)]
    simp_rw [hlog_scaled]
    have hd_succ : d = (d - 1) + 1 := by omega
    have hcminus_pos : 0 < c - 1 := by linarith
    have hroot_split :
        (c - 1) *
            ((∑ x ∈ Finset.range (d - 1), (w x : ℝ) * c ^ x) +
              (w (d - 1) : ℝ) * c ^ (d - 1)) =
          (W : ℝ) * c ^ (d - 1) := by
      have hsum :
          (∑ x ∈ Finset.range d, (w x : ℝ) * c ^ x) =
            (∑ x ∈ Finset.range (d - 1), (w x : ℝ) * c ^ x) +
              (w (d - 1) : ℝ) * c ^ (d - 1) := by
        rw [hd_succ, Finset.sum_range_succ]
        have hpred : d - 1 + 1 = d := Nat.succ_pred_eq_of_pos hd
        simp [hpred]
      unfold weighted_root_polynomial_value at hroot
      rw [hsum] at hroot
      exact sub_eq_zero.mp hroot
    have hcoeff_identity :
        (W : ℝ) / (c - 1) +
            ∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ x =
          (w (d - 1) : ℝ) * c ^ (d - 1) := by
      have hgeom : (c - 1) * (∑ x ∈ Finset.range (d - 1), c ^ x) = c ^ (d - 1) - 1 := by
        simpa using mul_geom_sum c (d - 1)
      have hsum_expand :
          (∑ x ∈ Finset.range (d - 1), ((W : ℝ) * c ^ x - c ^ x * (w x : ℝ))) =
            (W : ℝ) * (∑ x ∈ Finset.range (d - 1), c ^ x) -
              ∑ x ∈ Finset.range (d - 1), (w x : ℝ) * c ^ x := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
        simp [mul_comm]
      field_simp [ne_of_gt hcminus_pos]
      ring_nf
      rw [hsum_expand]
      nlinarith [hroot_split, hgeom]
    have hdelta_loss_core : delta_sequence Q / (1 + delta_sequence Q) =
        (1 : ℝ) / ((((Q : ℝ) + 1) ^ 2) + 1) := by
      unfold delta_sequence
      field_simp
    have hMdiv_sub_core : root_scaled_log a c (Q + 1) / (1 + delta_sequence Q) =
        root_scaled_log a c (Q + 1) -
          (delta_sequence Q / (1 + delta_sequence Q)) * root_scaled_log a c (Q + 1) := by
      field_simp [ne_of_gt hone_delta_pos]
      ring
    have hwlast_real_core : (1 : ℝ) ≤ (w (d - 1) : ℝ) := by exact_mod_cast hwlast
    have hscalar_part_core :
        ((w (d - 1) : ℝ) * c ^ (Q + 1)) *
            (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) -
          (w (d - 1) : ℝ) * (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) ≤
        -1 / (((Q : ℝ) + 1) ^ 2 + 1) *
          (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) := by
      rw [hMdiv_sub_core, hdelta_loss_core]
      ring_nf
      have heps_nonneg' : 0 ≤ (2 + (Q : ℝ) * 2 + (Q : ℝ) ^ 2)⁻¹ := by
        apply inv_nonneg.mpr
        have hQ_nonneg : 0 ≤ (Q : ℝ) := by exact_mod_cast Nat.zero_le Q
        exact add_nonneg (add_nonneg (by norm_num) (mul_nonneg hQ_nonneg (by norm_num)))
          (sq_nonneg (Q : ℝ))
      have hcQM_nonneg' : 0 ≤ c * c ^ Q * root_scaled_log a c (1 + Q) := by
        exact mul_nonneg (mul_nonneg (le_of_lt hcpos) (pow_nonneg (le_of_lt hcpos) Q))
          (hscaled_log_nonneg (1 + Q))
      have hprod_nonneg :
          0 ≤ c * c ^ Q * root_scaled_log a c (1 + Q) *
            (2 + (Q : ℝ) * 2 + (Q : ℝ) ^ 2)⁻¹ := by
        exact mul_nonneg hcQM_nonneg' heps_nonneg'
      nlinarith [hwlast_real_core, hprod_nonneg]
    by_cases hPN : P ≤ N
    · have hlen : Q + 1 - P = (N - P) + (d - 1) := by omega
      rw [hlen, Finset.sum_range_add]
      rw [hd_succ, Finset.sum_range_succ]
      have hlast : N + (d - 1) = Q + 1 := by omega
      have hshift : ∀ x : ℕ, P + (N - P + x) = N + x := by
        intro x
        omega
      simp [hlast, hshift]
      have hprefix_le :
          (W : ℝ) * (∑ x ∈ Finset.range (N - P),
              c ^ (P + x) * root_scaled_log a c (P + x)) ≤
            (W : ℝ) * (∑ x ∈ Finset.range (N - P),
              c ^ (P + x) * (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q))) := by
        apply mul_le_mul_of_nonneg_left
        · apply Finset.sum_le_sum
          intro x hx
          apply mul_le_mul_of_nonneg_left
          · apply hpeak_le
            · omega
            · have hxlt : x < N - P := by simpa using hx
              omega
          · exact le_of_lt (pow_pos hcpos (P + x))
        · positivity
      have hwindow_le :
          (W : ℝ) * (∑ x ∈ Finset.range (d - 1),
              c ^ (N + x) * root_scaled_log a c (N + x)) -
              ∑ x ∈ Finset.range (d - 1),
                (w x : ℝ) * (c ^ (N + x) * root_scaled_log a c (N + x)) ≤
            ∑ x ∈ Finset.range (d - 1),
              ((W : ℝ) - (w x : ℝ)) *
                (c ^ (N + x) * (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q))) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum
        intro x hx
        have hxlt : x < d - 1 := by simpa using hx
        have hxlt_d : x < d := by omega
        have hcoef_nonneg : 0 ≤ (W : ℝ) - (w x : ℝ) := by
          have hwle : (w x : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW.1 x hxlt_d
          exact sub_nonneg.mpr hwle
        have hmu_le : root_scaled_log a c (N + x) ≤
            root_scaled_log a c (Q + 1) / (1 + delta_sequence Q) := by
          apply hpeak_le
          · omega
          · omega
        have hterm_le : c ^ (N + x) * root_scaled_log a c (N + x) ≤
            c ^ (N + x) * (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) := by
          exact mul_le_mul_of_nonneg_left hmu_le (le_of_lt (pow_pos hcpos (N + x)))
        convert mul_le_mul_of_nonneg_left hterm_le hcoef_nonneg using 1 <;> ring
      have hprefix_geom_le :
          (∑ x ∈ Finset.range (N - P), c ^ (P + x)) ≤ c ^ N / (c - 1) := by
        have hprefix_geom_eq :
            (∑ x ∈ Finset.range (N - P), c ^ (P + x)) = (c ^ N - c ^ P) / (c - 1) := by
          rw [← Finset.sum_Ico_eq_sum_range]
          exact geom_sum_Ico (by linarith) hPN
        rw [hprefix_geom_eq]
        rw [div_le_div_iff_of_pos_right hcminus_pos]
        nlinarith [pow_nonneg (le_of_lt hcpos) P]
      have hwindow_scale :
          (∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ (N + x)) =
            c ^ N * (∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        rw [pow_add]
        ring
      have hcoeff_scaled_eq :
          (W : ℝ) * (c ^ N / (c - 1)) +
              c ^ N * (∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ x) =
            (w (d - 1) : ℝ) * c ^ (Q + 1) := by
        calc
          (W : ℝ) * (c ^ N / (c - 1)) +
              c ^ N * (∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ x)
              = c ^ N * ((W : ℝ) / (c - 1) +
                  ∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ x) := by ring
          _ = c ^ N * ((w (d - 1) : ℝ) * c ^ (d - 1)) := by rw [hcoeff_identity]
          _ = (w (d - 1) : ℝ) * (c ^ N * c ^ (d - 1)) := by ring
          _ = (w (d - 1) : ℝ) * c ^ (Q + 1) := by
            rw [← pow_add, hlast]
      have hcoeff_scaled_le :
          (W : ℝ) * (∑ x ∈ Finset.range (N - P), c ^ (P + x)) +
              ∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ (N + x) ≤
            (w (d - 1) : ℝ) * c ^ (Q + 1) := by
        rw [hwindow_scale]
        nlinarith [mul_le_mul_of_nonneg_left hprefix_geom_le (by positivity : 0 ≤ (W : ℝ)), hcoeff_scaled_eq]
      have hprefix_factor :
          (W : ℝ) * (∑ x ∈ Finset.range (N - P),
              c ^ (P + x) * (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q))) =
            ((W : ℝ) * (∑ x ∈ Finset.range (N - P), c ^ (P + x))) *
              (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) := by
        rw [← Finset.sum_mul]
        ring
      have hwindow_factor :
          (∑ x ∈ Finset.range (d - 1),
              ((W : ℝ) - (w x : ℝ)) *
                (c ^ (N + x) * (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)))) =
            (∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ (N + x)) *
              (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) := by
        calc
          (∑ x ∈ Finset.range (d - 1),
              ((W : ℝ) - (w x : ℝ)) *
                (c ^ (N + x) * (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q))))
              = ∑ x ∈ Finset.range (d - 1),
                  (((W : ℝ) - (w x : ℝ)) * c ^ (N + x)) *
                    (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) := by
                apply Finset.sum_congr rfl
                intro x hx
                ring
          _ = (∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ (N + x)) *
              (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) := by
                rw [Finset.sum_mul]
      have hdelta_loss : delta_sequence Q / (1 + delta_sequence Q) =
          (1 : ℝ) / ((((Q : ℝ) + 1) ^ 2) + 1) := by
        unfold delta_sequence
        field_simp
      have hM_nonneg : 0 ≤ root_scaled_log a c (Q + 1) := hscaled_log_nonneg (Q + 1)
      have hMdiv_nonneg : 0 ≤ root_scaled_log a c (Q + 1) / (1 + delta_sequence Q) := by
        exact div_nonneg hM_nonneg (le_of_lt hone_delta_pos)
      have hwlast_real : (1 : ℝ) ≤ (w (d - 1) : ℝ) := by exact_mod_cast hwlast
      have hcoeff_times_le :
          ((W : ℝ) * (∑ x ∈ Finset.range (N - P), c ^ (P + x)) +
              ∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ (N + x)) *
              (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) ≤
            ((w (d - 1) : ℝ) * c ^ (Q + 1)) *
              (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) := by
        exact mul_le_mul_of_nonneg_right hcoeff_scaled_le hMdiv_nonneg
      have hactual_le :
          (W : ℝ) *
              ((∑ x ∈ Finset.range (N - P), c ^ (P + x) * root_scaled_log a c (P + x)) +
                ∑ x ∈ Finset.range (d - 1), c ^ (N + x) * root_scaled_log a c (N + x)) -
              ((∑ x ∈ Finset.range (d - 1),
                  (w x : ℝ) * (c ^ (N + x) * root_scaled_log a c (N + x))) +
                (w (d - 1) : ℝ) * (c ^ (Q + 1) * root_scaled_log a c (Q + 1))) ≤
            (((W : ℝ) * (∑ x ∈ Finset.range (N - P), c ^ (P + x)) +
                ∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ (N + x)) *
                (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q))) -
              (w (d - 1) : ℝ) * (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) := by
        nlinarith [hprefix_le, hwindow_le, hprefix_factor, hwindow_factor]
      have hMdiv_sub : root_scaled_log a c (Q + 1) / (1 + delta_sequence Q) =
          root_scaled_log a c (Q + 1) -
            (delta_sequence Q / (1 + delta_sequence Q)) * root_scaled_log a c (Q + 1) := by
        field_simp [ne_of_gt hone_delta_pos]
        ring
      have hloss_le :
          (((W : ℝ) * (∑ x ∈ Finset.range (N - P), c ^ (P + x)) +
              ∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ (N + x)) *
              (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q))) -
            (w (d - 1) : ℝ) * (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) ≤
          -1 / (((Q : ℝ) + 1) ^ 2 + 1) * (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) := by
        have hcoeff_part :
            (((W : ℝ) * (∑ x ∈ Finset.range (N - P), c ^ (P + x)) +
                ∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ (N + x)) *
                (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q))) -
              (w (d - 1) : ℝ) * (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) ≤
            ((w (d - 1) : ℝ) * c ^ (Q + 1)) *
                (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) -
              (w (d - 1) : ℝ) * (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) := by
          exact sub_le_sub_right hcoeff_times_le _
        have hscalar_part :
            ((w (d - 1) : ℝ) * c ^ (Q + 1)) *
                (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) -
              (w (d - 1) : ℝ) * (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) ≤
            -1 / (((Q : ℝ) + 1) ^ 2 + 1) *
              (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) := hscalar_part_core
        exact le_trans hcoeff_part hscalar_part
      exact sub_le_iff_le_add.mp (le_trans hactual_le hloss_le)
    · have hNP : N < P := by omega
      have hlen_den : d = (P - N) + ((Q + 1 - P) + 1) := by omega
      rw [hlen_den, Finset.sum_range_add]
      rw [Finset.sum_range_succ]
      have hshift₂ : ∀ x : ℕ, N + (P - N + x) = P + x := by
        intro x
        omega
      have hlast₂ : N + (P - N + (Q + 1 - P)) = Q + 1 := by omega
      have hlast_w₂ : P - N + (Q + 1 - P) = d - 1 := by omega
      have hlast_full₂ : N + (d - 1) = Q + 1 := by omega
      have hlast_idx₂ : P + (Q + 1 - P) = Q + 1 := by omega
      simp [hshift₂, hlast_w₂, hlast_full₂]
      have hbefore_nonneg :
          0 ≤ ∑ x ∈ Finset.range (P - N),
            (w x : ℝ) * (c ^ (N + x) * root_scaled_log a c (N + x)) := by
        apply Finset.sum_nonneg
        intro x hx
        exact mul_nonneg (by positivity)
          (mul_nonneg (pow_nonneg (le_of_lt hcpos) (N + x)) (hscaled_log_nonneg (N + x)))
      have hoverlap_le :
          (W : ℝ) * (∑ x ∈ Finset.range (Q + 1 - P),
              c ^ (P + x) * root_scaled_log a c (P + x)) -
              ∑ x ∈ Finset.range (Q + 1 - P),
                (w (P - N + x) : ℝ) * (c ^ (P + x) * root_scaled_log a c (P + x)) ≤
            ∑ x ∈ Finset.range (Q + 1 - P),
              ((W : ℝ) - (w (P - N + x) : ℝ)) *
                (c ^ (P + x) * (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q))) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum
        intro x hx
        have hxlt : x < Q + 1 - P := by simpa using hx
        have hidx_lt : P - N + x < d := by omega
        have hcoef_nonneg : 0 ≤ (W : ℝ) - (w (P - N + x) : ℝ) := by
          have hwle : (w (P - N + x) : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW.1 (P - N + x) hidx_lt
          exact sub_nonneg.mpr hwle
        have hmu_le : root_scaled_log a c (P + x) ≤
            root_scaled_log a c (Q + 1) / (1 + delta_sequence Q) := by
          apply hpeak_le
          · omega
          · omega
        have hterm_le : c ^ (P + x) * root_scaled_log a c (P + x) ≤
            c ^ (P + x) * (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) := by
          exact mul_le_mul_of_nonneg_left hmu_le (le_of_lt (pow_pos hcpos (P + x)))
        convert mul_le_mul_of_nonneg_left hterm_le hcoef_nonneg using 1 <;> ring
      have hcoeff_identity₂ :
          (W : ℝ) / (c - 1) +
              ∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ x =
            (w (d - 1) : ℝ) * c ^ (d - 1) := hcoeff_identity
      have hwindow_scale₂ :
          (∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ (N + x)) =
            c ^ N * (∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        rw [pow_add]
        ring
      have hfull_coeff_le₂ :
          ∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ (N + x) ≤
            (w (d - 1) : ℝ) * c ^ (Q + 1) := by
        have hcoeff_scaled_eq :
            (W : ℝ) * (c ^ N / (c - 1)) +
                c ^ N * (∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ x) =
              (w (d - 1) : ℝ) * c ^ (Q + 1) := by
          calc
            (W : ℝ) * (c ^ N / (c - 1)) +
                c ^ N * (∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ x)
                = c ^ N * ((W : ℝ) / (c - 1) +
                    ∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ x) := by ring
            _ = c ^ N * ((w (d - 1) : ℝ) * c ^ (d - 1)) := by rw [hcoeff_identity₂]
            _ = (w (d - 1) : ℝ) * (c ^ N * c ^ (d - 1)) := by ring
            _ = (w (d - 1) : ℝ) * c ^ (Q + 1) := by
              rw [← pow_add, hlast_full₂]
        rw [hwindow_scale₂]
        have hnonneg_prefix_coeff : 0 ≤ (W : ℝ) * (c ^ N / (c - 1)) := by positivity
        have hle :
            c ^ N * (∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ x) ≤
              (W : ℝ) * (c ^ N / (c - 1)) +
                c ^ N * (∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ x) :=
          le_add_of_nonneg_left hnonneg_prefix_coeff
        exact hle.trans_eq hcoeff_scaled_eq
      have htail_coeff_le₂ :
          ∑ x ∈ Finset.range (Q + 1 - P),
              ((W : ℝ) - (w (P - N + x) : ℝ)) * c ^ (P + x) ≤
            (w (d - 1) : ℝ) * c ^ (Q + 1) := by
        have htail_len₂ : d - 1 = (P - N) + (Q + 1 - P) := by omega
        have hfull_split₂ :
            (∑ x ∈ Finset.range (d - 1), ((W : ℝ) - (w x : ℝ)) * c ^ (N + x)) =
              (∑ x ∈ Finset.range (P - N), ((W : ℝ) - (w x : ℝ)) * c ^ (N + x)) +
                ∑ x ∈ Finset.range (Q + 1 - P),
                  ((W : ℝ) - (w (P - N + x) : ℝ)) * c ^ (P + x) := by
          rw [htail_len₂, Finset.sum_range_add]
          simp [hshift₂]
        have hprefix_coeff_nonneg₂ :
            0 ≤ ∑ x ∈ Finset.range (P - N), ((W : ℝ) - (w x : ℝ)) * c ^ (N + x) := by
          apply Finset.sum_nonneg
          intro x hx
          have hxlt : x < P - N := by simpa using hx
          have hidx_lt : x < d := by omega
          have hcoef_nonneg : 0 ≤ (W : ℝ) - (w x : ℝ) := by
            have hwle : (w x : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW.1 x hidx_lt
            exact sub_nonneg.mpr hwle
          exact mul_nonneg hcoef_nonneg (pow_nonneg (le_of_lt hcpos) (N + x))
        have htail_le_full :
            (∑ x ∈ Finset.range (Q + 1 - P),
                ((W : ℝ) - (w (P - N + x) : ℝ)) * c ^ (P + x)) ≤
              (∑ x ∈ Finset.range (P - N), ((W : ℝ) - (w x : ℝ)) * c ^ (N + x)) +
                ∑ x ∈ Finset.range (Q + 1 - P),
                  ((W : ℝ) - (w (P - N + x) : ℝ)) * c ^ (P + x) :=
          le_add_of_nonneg_left hprefix_coeff_nonneg₂
        rw [← hfull_split₂] at htail_le_full
        exact le_trans htail_le_full hfull_coeff_le₂
      have htail_factor₂ :
          (∑ x ∈ Finset.range (Q + 1 - P),
              ((W : ℝ) - (w (P - N + x) : ℝ)) *
                (c ^ (P + x) * (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)))) =
            (∑ x ∈ Finset.range (Q + 1 - P),
              ((W : ℝ) - (w (P - N + x) : ℝ)) * c ^ (P + x)) *
                (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) := by
        calc
          (∑ x ∈ Finset.range (Q + 1 - P),
              ((W : ℝ) - (w (P - N + x) : ℝ)) *
                (c ^ (P + x) * (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q))))
              = ∑ x ∈ Finset.range (Q + 1 - P),
                  (((W : ℝ) - (w (P - N + x) : ℝ)) * c ^ (P + x)) *
                    (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) := by
                apply Finset.sum_congr rfl
                intro x hx
                ring
          _ = (∑ x ∈ Finset.range (Q + 1 - P),
              ((W : ℝ) - (w (P - N + x) : ℝ)) * c ^ (P + x)) *
                (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) := by
                rw [Finset.sum_mul]
      have hdelta_loss₂ : delta_sequence Q / (1 + delta_sequence Q) =
          (1 : ℝ) / ((((Q : ℝ) + 1) ^ 2) + 1) := by
        unfold delta_sequence
        field_simp
      have hM_nonneg₂ : 0 ≤ root_scaled_log a c (Q + 1) := hscaled_log_nonneg (Q + 1)
      have hMdiv_nonneg₂ : 0 ≤ root_scaled_log a c (Q + 1) / (1 + delta_sequence Q) := by
        exact div_nonneg hM_nonneg₂ (le_of_lt hone_delta_pos)
      have hwlast_real₂ : (1 : ℝ) ≤ (w (d - 1) : ℝ) := by exact_mod_cast hwlast
      have hcoeff_times_le₂ :
          (∑ x ∈ Finset.range (Q + 1 - P),
              ((W : ℝ) - (w (P - N + x) : ℝ)) * c ^ (P + x)) *
              (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) ≤
            ((w (d - 1) : ℝ) * c ^ (Q + 1)) *
              (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) := by
        exact mul_le_mul_of_nonneg_right htail_coeff_le₂ hMdiv_nonneg₂
      have hactual_le₂ :
          (W : ℝ) * (∑ x ∈ Finset.range (Q + 1 - P),
              c ^ (P + x) * root_scaled_log a c (P + x)) -
              (∑ x ∈ Finset.range (P - N),
                  (w x : ℝ) * (c ^ (N + x) * root_scaled_log a c (N + x)) +
                (∑ x ∈ Finset.range (Q + 1 - P),
                    (w (P - N + x) : ℝ) * (c ^ (P + x) * root_scaled_log a c (P + x)) +
                  (w (d - 1) : ℝ) * (c ^ (Q + 1) * root_scaled_log a c (Q + 1)))) ≤
            (∑ x ∈ Finset.range (Q + 1 - P),
                ((W : ℝ) - (w (P - N + x) : ℝ)) * c ^ (P + x)) *
                (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) -
              (w (d - 1) : ℝ) * (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) := by
        have hoverlap_factored := hoverlap_le
        rw [htail_factor₂] at hoverlap_factored
        linarith [hbefore_nonneg, hoverlap_factored]
      have hMdiv_sub₂ : root_scaled_log a c (Q + 1) / (1 + delta_sequence Q) =
          root_scaled_log a c (Q + 1) -
            (delta_sequence Q / (1 + delta_sequence Q)) * root_scaled_log a c (Q + 1) := by
        field_simp [ne_of_gt hone_delta_pos]
        ring
      have hloss_le₂ :
          (∑ x ∈ Finset.range (Q + 1 - P),
              ((W : ℝ) - (w (P - N + x) : ℝ)) * c ^ (P + x)) *
              (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) -
            (w (d - 1) : ℝ) * (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) ≤
          -1 / (((Q : ℝ) + 1) ^ 2 + 1) * (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) := by
        have hcoeff_part₂ :
            (∑ x ∈ Finset.range (Q + 1 - P),
                ((W : ℝ) - (w (P - N + x) : ℝ)) * c ^ (P + x)) *
                (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) -
              (w (d - 1) : ℝ) * (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) ≤
            ((w (d - 1) : ℝ) * c ^ (Q + 1)) *
                (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) -
              (w (d - 1) : ℝ) * (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) := by
          exact sub_le_sub_right hcoeff_times_le₂ _
        have hscalar_part₂ :
            ((w (d - 1) : ℝ) * c ^ (Q + 1)) *
                (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) -
              (w (d - 1) : ℝ) * (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) ≤
            -1 / (((Q : ℝ) + 1) ^ 2 + 1) *
              (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) := hscalar_part_core
        exact le_trans hcoeff_part₂ hscalar_part₂
      exact sub_le_iff_le_add.mp (le_trans hactual_le₂ hloss_le₂)

@[blueprint "lem:weighted-tail-case-large-denominator"
  (statement := /-- Let $d\ge 1$, let $\mathbf w=(w_j)$ have $w_{d-1}\ge 1$ and maximum $W$ on $0\le j<d$, let $c>1$ be the unique positive root of $(x-1)\sum_{j=0}^{d-1}w_jx^j-Wx^{d-1}$, and let positive sequences $a,b:\mathbb N\to\mathbb N$ satisfy that $a$ is non-decreasing, $0<\eta<\tau$, $b_n\le (n+1)^\eta$, $(n+1)^{1+\tau}\le\prod_{j=0}^{d-1}a_{n+j}^{w_j}$, and $\limsup a_n^{1/c^n}=\infty$. If there is an integer $M\ge 1$ with $1/M\le ((\tau-\eta)/(1+\tau))/2$ such that $D_N^M\le\prod_{j=0}^{d-1}a_{N+1+j}^{w_j}$ for arbitrarily large $N$, where $D_N=\prod_{k=0}^{N+d-1}a_k^W$, then for every $\varepsilon>0$ there are arbitrarily large $N$ such that $D_N\sum_{m\ge0} b_{N+1+m}/\prod_{j=0}^{d-1}a_{N+1+m+j}^{w_j}<\varepsilon$. -/)
  (proof := /-- Unpack \cref{def:weighted-irrationality-hypotheses} and \cref{def:large-denominator-case}, and put $\alpha=(\tau-\eta)/(1+\tau)$ as in \cref{def:polynomial-tail-exponent}, $x_n=\prod_{j=0}^{d-1}a_{n+j}^{w_j}$, and $y_n=b_n$. The hypotheses give $0<\alpha$, positivity of $x_n$, non-negativity of $y_n$, monotonicity of $x_n$, the bound $y_n\le(n+1)^\eta$, and the lower bound $(n+1)^{1+\tau}\le x_n$. Applying \cref{lem:dyadic-tail-polynomial-bound} on each interval $[N+1,R]$ bounds every finite partial sum of the tail from \cref{def:weighted-tail,def:weighted-reciprocal-term,def:weighted-window-product}; since these summands are non-negative, passage to the infinite sum gives $r_N\le C/x_{N+1}^{\alpha}$. The polynomial lower bound implies $x_{N+1}\to\infty$, hence $C x_{N+1}^{-\alpha/2}<\varepsilon$ eventually. For the frequently occurring large-denominator indices, \cref{def:large-denominator-case} gives $D_N^M\le x_{N+1}$, where $D_N$ is \cref{def:denominator-clearing-factor}, and $1/M\le\alpha/2$. Since $x_{N+1}\ge1$, this implies $D_N\le x_{N+1}^{\alpha/2}$, and therefore $D_N r_N\le Cx_{N+1}^{-\alpha/2}<\varepsilon$. Combining this eventual estimate with the frequent large-denominator indices proves the zero-liminf assertion in \cref{def:has-zero-liminf-at-top}. -/)
  (title := /-- Tail estimate in the large-denominator case -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_large_denominator (d : ℕ) (w : ℕ → ℕ) (W : ℕ)
    (c : ℝ) (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ)
    (hcase : large_denominator_case d w W a η τ) :
    has_zero_liminf_at_top
      (fun N : ℕ => (denominator_clearing_factor d W a N : ℝ) * weighted_tail d w a b N) := by
  rcases h with ⟨hd, hwlast, hW, hc, hroot, hroot_unique, ha_pos, hb_pos, ha_mono,
    hη_pos, hητ, hb_bound, hprod_poly, hlimsup⟩
  rcases hcase with ⟨M, hM_pos, hM_exponent, hM_freq⟩
  rcases dyadic_tail_polynomial_bound η τ hη_pos.le hητ with ⟨C, hC_pos, hC⟩
  let α : ℝ := polynomial_tail_exponent η τ
  let x : ℕ → ℝ := fun n => (weighted_window_product d w a n : ℝ)
  let y : ℕ → ℝ := fun n => (b n : ℝ)
  have hτ_pos : 0 < τ := lt_trans hη_pos hητ
  have hτ_one_pos : 0 < 1 + τ := by linarith
  have hα_pos : 0 < α := by
    dsimp [α, polynomial_tail_exponent]
    exact div_pos (sub_pos.mpr hητ) hτ_one_pos
  have hx_mono : Monotone x := by
    intro m n hmn
    dsimp [x, weighted_window_product]
    exact_mod_cast Finset.prod_le_prod (by
      intro j hj
      exact Nat.zero_le ((a (m + j)) ^ w j)) (by
      intro j hj
      exact Nat.pow_le_pow_left (ha_mono (Nat.add_le_add_right hmn j)) (w j))
  have hx_pos : ∀ n : ℕ, 0 < x n := by
    intro n
    dsimp [x, weighted_window_product]
    exact_mod_cast Finset.prod_pos (by
      intro j hj
      exact pow_pos (ha_pos (n + j)) (w j))
  have hy_nonneg : ∀ n : ℕ, 0 ≤ y n := by
    intro n
    dsimp [y]
    positivity
  have htail_bound : ∀ N : ℕ,
      weighted_tail d w a b N ≤ C / (x (N + 1)) ^ α := by
    intro N
    refine Real.tsum_le_of_sum_range_le ?_ ?_
    · intro n
      dsimp [weighted_reciprocal_term]
      exact div_nonneg (by positivity) (le_of_lt (by simpa [x] using hx_pos (N + 1 + n)))
    · intro n
      have hfinite_le :
          ∑ i ∈ Finset.range n, weighted_reciprocal_term d w a b (N + 1 + i) ≤
            ∑ k ∈ Finset.Icc (N + 1) (N + 1 + n), y k / x k := by
        calc
          ∑ i ∈ Finset.range n, weighted_reciprocal_term d w a b (N + 1 + i)
              = ∑ i ∈ Finset.range n, y (N + 1 + i) / x (N + 1 + i) := by
                apply Finset.sum_congr rfl
                intro i hi
                simp [weighted_reciprocal_term, x, y]
          _ = ∑ k ∈ Finset.Ico (N + 1) (N + 1 + n), y k / x k := by
                have hsub : N + (n + 1) - (N + 1) = n := by omega
                rw [Finset.sum_Ico_eq_sum_range]
                simp [hsub, Nat.add_comm, Nat.add_left_comm]
          _ ≤ ∑ k ∈ Finset.Icc (N + 1) (N + 1 + n), y k / x k := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro k hk
                  simp at hk ⊢
                  omega
                · intro k hkIcc hkNotIco
                  exact div_nonneg (hy_nonneg k) (le_of_lt (hx_pos k))
      refine le_trans hfinite_le ?_
      simpa [α] using hC x y (N + 1) (N + 1 + n) (by omega) (by omega) hx_mono
        (fun k hkQ hkR => hx_pos k)
        (fun k hkQ hkR => hy_nonneg k)
        (fun k hkQ hkR => by simpa [y] using hb_bound k)
        (fun k hkQ hkR => by simpa [x] using hprod_poly k)
  have hβ_pos : 0 < α / 2 := by positivity
  have hx_tendsto : Tendsto (fun N : ℕ => x (N + 1)) atTop atTop := by
    have hnat_tendsto : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    have hbase_tendsto : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop := by
      exact Filter.tendsto_atTop_mono (fun N => by nlinarith) hnat_tendsto
    have hpoly_tendsto : Tendsto (fun N : ℕ => ((N : ℝ) + 2) ^ (1 + τ)) atTop atTop :=
      (tendsto_rpow_atTop hτ_one_pos).comp hbase_tendsto
    refine Filter.tendsto_atTop_mono ?_ hpoly_tendsto
    intro N
    have hbase : (N : ℝ) + 1 + 1 = (N : ℝ) + 2 := by ring
    simpa [x, Nat.cast_add, Nat.cast_one, hbase] using hprod_poly (N + 1)
  intro ε hε
  have hsmall_eventually :
      ∀ᶠ N : ℕ in atTop, C * (x (N + 1)) ^ (-(α / 2)) < ε := by
    have hpow_tendsto : Tendsto (fun N : ℕ => (x (N + 1)) ^ (-(α / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hβ_pos).comp hx_tendsto
    have hscaled_tendsto : Tendsto (fun N : ℕ => C * (x (N + 1)) ^ (-(α / 2))) atTop (𝓝 0) := by
      simpa using hpow_tendsto.const_mul C
    exact hscaled_tendsto.eventually_lt_const hε
  exact (hM_freq.and_eventually hsmall_eventually).mono (fun N hN => by
    rcases hN with ⟨hlarge, hsmall⟩
    let D : ℝ := (denominator_clearing_factor d W a N : ℝ)
    let X : ℝ := x (N + 1)
    have hD_nonneg : 0 ≤ D := by
      dsimp [D]
      positivity
    have hX_pos : 0 < X := by
      dsimp [X]
      exact hx_pos (N + 1)
    have hX_nat_pos : 0 < weighted_window_product d w a (N + 1) := by
      have hX_pos_real : (0 : ℝ) < (weighted_window_product d w a (N + 1) : ℝ) := by
        simpa [X, x] using hX_pos
      exact_mod_cast hX_pos_real
    have hX_ge_one : 1 ≤ X := by
      dsimp [X, x]
      exact_mod_cast Nat.succ_le_of_lt hX_nat_pos
    have hM_pos_real : 0 < (M : ℝ) := by exact_mod_cast hM_pos
    have hlarge_rpow : D ^ (M : ℝ) ≤ X := by
      simpa [D, X, x, Real.rpow_natCast] using hlarge
    have hD_le_root : D ≤ X ^ ((M : ℝ)⁻¹) :=
      (Real.le_rpow_inv_iff_of_pos hD_nonneg hX_pos.le hM_pos_real).2 hlarge_rpow
    have hM_exponent' : (M : ℝ)⁻¹ ≤ α / 2 := by
      simpa [α, one_div] using hM_exponent
    have hD_le : D ≤ X ^ (α / 2) :=
      le_trans hD_le_root (Real.rpow_le_rpow_of_exponent_le hX_ge_one hM_exponent')
    have htail_le : weighted_tail d w a b N ≤ C / X ^ α := by
      simpa [X] using htail_bound N
    have hquot_nonneg : 0 ≤ C / X ^ α := by positivity
    have halg : X ^ (α / 2) * (C / X ^ α) = C * X ^ (-(α / 2)) := by
      calc
        X ^ (α / 2) * (C / X ^ α) = C * (X ^ (α / 2) / X ^ α) := by ring
        _ = C * X ^ (α / 2 - α) := by rw [← Real.rpow_sub hX_pos]
        _ = C * X ^ (-(α / 2)) := by
          congr 2
          ring
    have hscaled_le : D * weighted_tail d w a b N ≤ C * X ^ (-(α / 2)) := by
      calc
        D * weighted_tail d w a b N ≤ D * (C / X ^ α) :=
          mul_le_mul_of_nonneg_left htail_le hD_nonneg
        _ ≤ X ^ (α / 2) * (C / X ^ α) :=
          mul_le_mul_of_nonneg_right hD_le hquot_nonneg
        _ = C * X ^ (-(α / 2)) := halg
    exact lt_of_le_of_lt (by simpa [D, X] using hscaled_le) hsmall)

@[blueprint "lem:weighted-tail-case-exponential-sequence-root-scaled-log-frequently"
  (statement := /-- If $c>1$, $a$ is positive, and the root-scale limsup of $a$ at $c$ is infinite, then for every real $M$ the scaled logarithmic heights $\log(a_n)/c^n$ exceed $M$ for arbitrarily large $n$. -/)
  (proof := /-- Apply the root-scale limsup hypothesis from \cref{def:limsup-infinite-at-root} with the bound $e^M$. Taking logarithms and using positivity of $a_n$ and $c^n$ converts $e^M\le a_n^{1/c^n}$ into $M\le\log(a_n)/c^n$, which is \cref{def:root-scaled-log}. -/)
  (title := /-- Frequent lower bounds for scaled logarithms -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_exponential_sequence_root_scaled_log_frequently
    (a : ℕ → ℕ) (c : ℝ)
    (hc : 1 < c)
    (ha_pos : positive_nat_seq a)
    (hlim : limsup_infinite_at_root a c) :
    ∀ M : ℝ, Filter.Frequently (fun n : ℕ => M ≤ root_scaled_log a c n) atTop := by
  intro M
  have hfreq := hlim (Real.exp M)
  refine hfreq.mono ?_
  intro n hn
  unfold root_scaled_log
  have ha_pos_real : 0 < (a n : ℝ) := by
    exact_mod_cast ha_pos n
  have hc_pos : 0 < c := lt_trans zero_lt_one hc
  have hcpow_pos : 0 < c ^ n := pow_pos hc_pos n
  have hlog := Real.log_le_log (Real.exp_pos M) hn
  rw [Real.log_exp, Real.log_rpow ha_pos_real] at hlog
  field_simp [hcpow_pos.ne'] at hlog ⊢
  exact hlog

@[blueprint "lem:weighted-tail-case-exponential-sequence-delta-summable"
  (statement := /-- The auxiliary sequence $\delta_n=1/(n+1)^2$ is summable. -/)
  (proof := /-- This is the shifted real $p$-series with exponent $2>1$, using the definition \cref{def:delta-sequence}. -/)
  (title := /-- Summability of the delta sequence -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_exponential_sequence_delta_summable :
    Summable delta_sequence := by
  have hs0 : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) := by
    exact Real.summable_nat_rpow.mpr (by norm_num)
  have hs1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) := by
    simpa using ((summable_nat_add_iff 1).2 hs0)
  unfold delta_sequence
  convert hs1 using 1
  ext n
  norm_num [one_div, Real.rpow_natCast, Real.rpow_neg]
  rfl

@[blueprint "lem:weighted-tail-case-exponential-sequence-frequently-good-peaks"
  (statement := /-- If the scaled logarithmic heights $\mu_n=\log(a_n)/c^n$ exceed every real bound arbitrarily far out, then there are arbitrarily large peak indices $m$ for the sequence $\delta_n=1/(n+1)^2$ such that $\mu_{m+1}\ge1$. -/)
  (proof := /-- Apply \cref{lem:borel-peak-indices-infinite} using positivity of \cref{def:delta-sequence} and its summability from \cref{lem:weighted-tail-case-exponential-sequence-delta-summable}. Given a lower bound $N$, first choose $k\ge N$ with $\mu_k\ge1$, then choose a peak $m\ge k$. The peak inequality from \cref{def:is-peak-for} gives $\mu_{m+1}>(1+\delta_m)\mu_k\ge1$. -/)
  (title := /-- Frequently many peaks with height at least one -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_exponential_sequence_frequently_good_peaks
    (μ : ℕ → ℝ)
    (hμ : ∀ M : ℝ, Filter.Frequently (fun n : ℕ => M ≤ μ n) atTop) :
    Filter.Frequently
      (fun m : ℕ => is_peak_for μ delta_sequence m ∧ 1 ≤ μ (m + 1)) atTop := by
  have hδ_pos : ∀ n : ℕ, 0 < delta_sequence n := by
    intro n
    unfold delta_sequence
    positivity
  have hpeaks : Filter.Frequently (fun m : ℕ => is_peak_for μ delta_sequence m) atTop := by
    exact borel_peak_indices_infinite μ delta_sequence hδ_pos
      weighted_tail_case_exponential_sequence_delta_summable hμ
  rw [Filter.frequently_atTop]
  intro N
  rcases (hμ 1).forall_exists_of_atTop N with ⟨k, hNk, hk⟩
  rcases hpeaks.forall_exists_of_atTop k with ⟨m, hkm, hmpeak⟩
  refine ⟨m, le_trans hNk hkm, hmpeak, ?_⟩
  have hpeak := hmpeak k hkm
  have hfactor : 1 ≤ 1 + delta_sequence m := by
    linarith [hδ_pos m]
  have hmul : (1 : ℝ) ≤ (1 + delta_sequence m) * μ k := by
    have hmul' := mul_le_mul hfactor hk zero_le_one (by linarith [hδ_pos m])
    simpa using hmul'
  linarith

@[blueprint "lem:weighted-tail-case-exponential-sequence-first-window-bound"
  (statement := /-- At a peak index $Q$ with $d\le Q+1$, the clearing factor ending at $Q$ divided by the first tail window beginning at $Q+2-d$ is at most $a_{Q+1}^{-1/((Q+1)^2+1)}$. -/)
  (proof := /-- This is \cref{lem:weighted-local-peak-bound} with $P=0$ and $N=Q+2-d$. The identity $(Q+1-d)+d=Q+1$ rewrites the clearing factor as the product over $0\le k\le Q$, and the peak hypothesis is exactly \cref{def:is-peak-for}. -/)
  (title := /-- First exponential tail-window bound at a peak -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_exponential_sequence_first_window_bound
    (d : ℕ) (w : ℕ → ℕ) (W : ℕ) (c : ℝ) (a : ℕ → ℕ) (Q : ℕ)
    (hd : 0 < d)
    (hQd : d ≤ Q + 1)
    (hW : is_weight_maximum d w W)
    (hwlast : 1 ≤ w (d - 1))
    (hc : 1 < c)
    (hroot : weighted_root_polynomial_value d w W c = 0)
    (ha_pos : positive_nat_seq a)
    (hpeak : is_peak_for (root_scaled_log a c) delta_sequence Q) :
    (denominator_clearing_factor d W a (Q + 1 - d) : ℝ) /
        (weighted_window_product d w a (Q + 2 - d) : ℝ) ≤
      ((a (Q + 1) : ℝ) ^
        (-(1 : ℝ) / ((((Q : ℝ) + 1) ^ 2) + 1))) := by
  have hN : (Q + 2 - d) + d = Q + 2 := by
    exact Nat.sub_add_cancel (Nat.le_trans hQd (Nat.le_succ (Q + 1)))
  have hlocal := weighted_local_peak_bound d w W c a 0 Q (Q + 2 - d)
    hd (Nat.zero_le Q) hN hW hwlast hc hroot ha_pos (by
      intro k hk0 hkQ
      exact hpeak k hkQ)
  have hrange : Q + 1 - 0 = Q + 1 := by omega
  have hclear : (Q + 1 - d) + d = Q + 1 := Nat.sub_add_cancel hQd
  simpa [denominator_clearing_factor, hclear, hrange, Finset.prod_pow] using hlocal

@[blueprint "lem:weighted-tail-case-exponential-sequence-window-ratio-le"
  (statement := /-- If $a$ is positive and non-decreasing and $w_{d-1}\ge1$, then shifting a weighted window forward by $m$ decreases the quotient of the old and new windows by at least the quotient of their last entries. -/)
  (proof := /-- Split both weighted products from \cref{def:weighted-window-product} into the first $d-1$ factors and the last factor. Monotonicity of $a$ bounds the prefix product after the shift below the original prefix product, while $w_{d-1}\ge1$ gives $a_{n+d-1}^{w_{d-1}}a_{n+m+d-1}\le a_{n+m+d-1}^{w_{d-1}}a_{n+d-1}$. Dividing by the positive products gives the stated ratio. -/)
  (title := /-- Ratio bound for shifted weighted windows -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_exponential_sequence_window_ratio_le
    (d : ℕ) (w a : ℕ → ℕ) (n m : ℕ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a) :
    (weighted_window_product d w a n : ℝ) /
        (weighted_window_product d w a (n + m) : ℝ) ≤
      (a (n + d - 1) : ℝ) / (a (n + m + d - 1) : ℝ) := by
  let e : ℕ := d - 1
  have hd_eq : d = e + 1 := by
    dsimp [e]
    exact (Nat.succ_pred_eq_of_pos hd).symm
  have hlast_nm : n + m + d - 1 = n + m + e := by omega
  have hlast_n : n + d - 1 = n + e := by omega
  have hprefix_le :
      (∏ j ∈ Finset.range e, ((a (n + j) : ℝ) ^ (w j))) ≤
        ∏ j ∈ Finset.range e, ((a (n + m + j) : ℝ) ^ (w j)) := by
    apply Finset.prod_le_prod
    · intro j hj
      positivity
    · intro j hj
      have hmono : a (n + j) ≤ a (n + m + j) := by
        apply ha_mono
        omega
      exact_mod_cast pow_le_pow_left₀ (by positivity : (0 : ℕ) ≤ a (n + j)) hmono (w j)
  have hprefix_nonneg :
      0 ≤ (∏ j ∈ Finset.range e, ((a (n + j) : ℝ) ^ (w j))) := by
    positivity
  have hprefix_shift_nonneg :
      0 ≤ (∏ j ∈ Finset.range e, ((a (n + m + j) : ℝ) ^ (w j))) := by
    positivity
  have hlast_le : (a (n + e) : ℝ) ≤ (a (n + m + e) : ℝ) := by
    exact_mod_cast ha_mono (by omega : n + e ≤ n + m + e)
  have hlast_pos : 0 < (a (n + e) : ℝ) := by
    exact_mod_cast ha_pos (n + e)
  have hlast_shift_pos : 0 < (a (n + m + e) : ℝ) := by
    exact_mod_cast ha_pos (n + m + e)
  have hratio_base_nonneg : 0 ≤ (a (n + e) : ℝ) / (a (n + m + e) : ℝ) := by positivity
  have hratio_base_le_one : (a (n + e) : ℝ) / (a (n + m + e) : ℝ) ≤ 1 := by
    exact (div_le_one hlast_shift_pos).2 hlast_le
  have hpow_ratio :
      ((a (n + e) : ℝ) / (a (n + m + e) : ℝ)) ^ (w (d - 1)) ≤
        (a (n + e) : ℝ) / (a (n + m + e) : ℝ) := by
    simpa using pow_le_pow_of_le_one hratio_base_nonneg hratio_base_le_one hwlast
  have hlast_cross :
      ((a (n + e) : ℝ) ^ (w (d - 1))) * (a (n + m + e) : ℝ) ≤
        ((a (n + m + e) : ℝ) ^ (w (d - 1))) * (a (n + e) : ℝ) := by
    have hden_ne : (a (n + m + e) : ℝ) ≠ 0 := ne_of_gt hlast_shift_pos
    have hpow_eq :
        ((a (n + e) : ℝ) / (a (n + m + e) : ℝ)) ^ (w (d - 1)) =
          ((a (n + e) : ℝ) ^ (w (d - 1))) /
            ((a (n + m + e) : ℝ) ^ (w (d - 1))) := by
      exact div_pow _ _ _
    rw [hpow_eq] at hpow_ratio
    field_simp [hden_ne, pow_ne_zero _ hden_ne] at hpow_ratio
    simpa [mul_comm, mul_left_comm, mul_assoc] using hpow_ratio
  have hcross :
      ((∏ j ∈ Finset.range e, ((a (n + j) : ℝ) ^ (w j))) *
          ((a (n + e) : ℝ) ^ (w (d - 1)))) * (a (n + m + e) : ℝ) ≤
        (a (n + e) : ℝ) *
          ((∏ j ∈ Finset.range e, ((a (n + m + j) : ℝ) ^ (w j))) *
            ((a (n + m + e) : ℝ) ^ (w (d - 1)))) := by
    have hmul := mul_le_mul hprefix_le hlast_cross
      (mul_nonneg (pow_nonneg (le_of_lt hlast_pos) _) (le_of_lt hlast_shift_pos))
      hprefix_shift_nonneg
    nlinarith
  have hden_pos : 0 < (weighted_window_product d w a (n + m) : ℝ) := by
    have hden_pos_nat : 0 < weighted_window_product d w a (n + m) := by
      unfold weighted_window_product
      apply Finset.prod_pos
      intro j hj
      exact pow_pos (ha_pos (n + m + j)) (w j)
    exact_mod_cast hden_pos_nat
  have hlast_shift_ne : (a (n + m + d - 1) : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast ha_pos (n + m + d - 1))
  have hcross_window :
      (weighted_window_product d w a n : ℝ) * (a (n + m + d - 1) : ℝ) ≤
        (a (n + d - 1) : ℝ) * (weighted_window_product d w a (n + m) : ℝ) := by
    unfold weighted_window_product
    rw [hd_eq]
    simp only [Finset.prod_range_succ]
    simpa [e, mul_comm, mul_left_comm, mul_assoc, add_assoc] using hcross
  field_simp [hden_pos.ne', hlast_shift_ne]
  simpa [mul_comm, mul_left_comm, mul_assoc, add_assoc] using hcross_window

@[blueprint "lem:weighted-tail-case-exponential-sequence-scaled-term-bound"
  (statement := /-- If a clearing factor $K$ divided by the first weighted window at $n$ is at most $A$, then each later scaled weighted summand is bounded by $A$ times the last-entry ratio bound. -/)
  (proof := /-- Rewrite the scaled summand using \cref{def:weighted-reciprocal-term} as the product of $K$ over the first window, the quotient of the first window by the shifted window, and $b_{n+m}$. Apply \cref{lem:weighted-tail-case-exponential-sequence-window-ratio-le} to the window quotient and then rearrange the positive factors. -/)
  (title := /-- Pointwise scaled exponential-tail summand bound -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_exponential_sequence_scaled_term_bound
    (d : ℕ) (w a b : ℕ → ℕ) (K n m : ℕ) (A : ℝ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b)
    (ha_mono : Monotone a)
    (hA_nonneg : 0 ≤ A)
    (hfirst : (K : ℝ) / (weighted_window_product d w a n : ℝ) ≤ A) :
    (K : ℝ) * weighted_reciprocal_term d w a b (n + m) ≤
      A * (a (n + d - 1) : ℝ) *
        ((b (n + m) : ℝ) / (a (n + m + d - 1) : ℝ)) := by
  have hratio := weighted_tail_case_exponential_sequence_window_ratio_le d w a n m
    hd hwlast ha_pos ha_mono
  have hwin_pos : 0 < (weighted_window_product d w a n : ℝ) := by
    have hwin_pos_nat : 0 < weighted_window_product d w a n := by
      unfold weighted_window_product
      apply Finset.prod_pos
      intro j hj
      exact pow_pos (ha_pos (n + j)) (w j)
    exact_mod_cast hwin_pos_nat
  have hwin_shift_pos : 0 < (weighted_window_product d w a (n + m) : ℝ) := by
    have hwin_pos_nat : 0 < weighted_window_product d w a (n + m) := by
      unfold weighted_window_product
      apply Finset.prod_pos
      intro j hj
      exact pow_pos (ha_pos (n + m + j)) (w j)
    exact_mod_cast hwin_pos_nat
  have hlast_shift_pos : 0 < (a (n + m + d - 1) : ℝ) := by
    exact_mod_cast ha_pos (n + m + d - 1)
  have hb_nonneg : 0 ≤ (b (n + m) : ℝ) := by
    exact_mod_cast Nat.zero_le (b (n + m))
  have hratio_nonneg : 0 ≤ (weighted_window_product d w a n : ℝ) /
      (weighted_window_product d w a (n + m) : ℝ) := by
    positivity
  have hprod_le :
      ((K : ℝ) / (weighted_window_product d w a n : ℝ)) *
          ((weighted_window_product d w a n : ℝ) /
            (weighted_window_product d w a (n + m) : ℝ)) ≤
        A * ((a (n + d - 1) : ℝ) / (a (n + m + d - 1) : ℝ)) := by
    exact mul_le_mul hfirst hratio hratio_nonneg hA_nonneg
  have hterm_eq :
      (K : ℝ) * weighted_reciprocal_term d w a b (n + m) =
        (((K : ℝ) / (weighted_window_product d w a n : ℝ)) *
          ((weighted_window_product d w a n : ℝ) /
            (weighted_window_product d w a (n + m) : ℝ))) * (b (n + m) : ℝ) := by
    unfold weighted_reciprocal_term
    field_simp [hwin_pos.ne', hwin_shift_pos.ne']
  calc
    (K : ℝ) * weighted_reciprocal_term d w a b (n + m)
        = (((K : ℝ) / (weighted_window_product d w a n : ℝ)) *
          ((weighted_window_product d w a n : ℝ) /
            (weighted_window_product d w a (n + m) : ℝ))) * (b (n + m) : ℝ) := hterm_eq
    _ ≤ (A * ((a (n + d - 1) : ℝ) / (a (n + m + d - 1) : ℝ))) *
          (b (n + m) : ℝ) := by
        exact mul_le_mul_of_nonneg_right hprod_le hb_nonneg
    _ = A * (a (n + d - 1) : ℝ) *
          ((b (n + m) : ℝ) / (a (n + m + d - 1) : ℝ)) := by
        field_simp [hlast_shift_pos.ne']

@[blueprint "lem:weighted-tail-case-exponential-sequence-shifted-last-tail-bound"
  (statement := /-- A dyadic exponential estimate for $a_k$ makes the shifted tail $\sum_{m\ge0} b_{n+m}/a_{n+m+d-1}$ summable and bounds its sum by the logarithmic dyadic bound starting at $n+d-1$. -/)
  (proof := /-- For each finite partial sum, rewrite the range in $m$ as the original-index interval $[n+d-1,n+d-1+r)$. This interval is contained in $[n+d-1,n+d-1+r]$, and the extra terms are non-negative. The supplied dyadic estimate then applies with $x_k=a_k$ and $y_k=b_{k+1-d}$. The numerator bound follows from $b_s\le(s+1)^\eta$ and $s=k+1-d\le k$. Passing from finite partial sums to the infinite sum uses non-negativity. -/)
  (title := /-- Dyadic bound for shifted last-coordinate tails -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_exponential_sequence_shifted_last_tail_bound
    (d : ℕ) (a b : ℕ → ℕ) (η C : ℝ) (n : ℕ)
    (hd : 0 < d)
    (hη_nonneg : 0 ≤ η)
    (hn : 1 ≤ n + d - 1)
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (hb_bound : ∀ s : ℕ, (b s : ℝ) ≤ ((s : ℝ) + 1) ^ η)
    (hcase : exponential_sequence_case a)
    (hC : ∀ (x y : ℕ → ℝ) (Q R : ℕ),
        1 ≤ Q →
        Q ≤ R →
        Monotone x →
        (∀ k : ℕ, Q ≤ k → k ≤ R → 0 < x k) →
        (∀ k : ℕ, Q ≤ k → k ≤ R → 0 ≤ y k) →
        (∀ k : ℕ, Q ≤ k → k ≤ R → y k ≤ ((k : ℝ) + 1) ^ η) →
        (∀ k : ℕ, Q ≤ k → k ≤ R → Real.exp (k : ℝ) ≤ x k) →
        ∑ k ∈ Finset.Icc Q R, y k / x k ≤
          C * ((Real.log (x Q)) ^ (1 + η)) / x Q) :
    Summable (fun m : ℕ => (b (n + m) : ℝ) / (a (n + m + d - 1) : ℝ)) ∧
      (∑' m : ℕ, (b (n + m) : ℝ) / (a (n + m + d - 1) : ℝ)) ≤
        C * ((Real.log (a (n + d - 1) : ℝ)) ^ (1 + η)) /
          (a (n + d - 1) : ℝ) := by
  let q : ℕ := n + d - 1
  let y : ℕ → ℝ := fun k => (b (k + 1 - d) : ℝ)
  have hq_def : q = n + d - 1 := rfl
  have hq_sub : ∀ m : ℕ, q + m + 1 - d = n + m := by
    intro m
    dsimp [q]
    omega
  have hq_one : 1 ≤ q := by simpa [q] using hn
  have hx_mono : Monotone (fun k : ℕ => (a k : ℝ)) := by
    intro i j hij
    simpa using (show (a i : ℝ) ≤ (a j : ℝ) by exact_mod_cast ha_mono hij)
  have hfinite : ∀ r : ℕ,
      ∑ m ∈ Finset.range r, (b (n + m) : ℝ) / (a (n + m + d - 1) : ℝ) ≤
        C * ((Real.log (a q : ℝ)) ^ (1 + η)) / (a q : ℝ) := by
    intro r
    have hrange_eq :
        ∑ m ∈ Finset.range r, (b (n + m) : ℝ) / (a (n + m + d - 1) : ℝ) =
          ∑ k ∈ Finset.Ico q (q + r), y k / (a k : ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hqr : q + r - q = r := by omega
      rw [hqr]
      apply Finset.sum_congr rfl
      intro m hm
      have hidx : q + m = n + m + d - 1 := by
        dsimp [q]
        omega
      have hsub : n + m + d - 1 + 1 - d = n + m := by omega
      simp [y, hidx, hsub]
    have hsubset : Finset.Ico q (q + r) ⊆ Finset.Icc q (q + r) := by
      intro k hk
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢
      omega
    have hnonneg_extra : ∀ k ∈ Finset.Icc q (q + r), k ∉ Finset.Ico q (q + r) →
        0 ≤ y k / (a k : ℝ) := by
      intro k hk hki
      dsimp [y]
      positivity
    have hsum_subset :
        ∑ k ∈ Finset.Ico q (q + r), y k / (a k : ℝ) ≤
          ∑ k ∈ Finset.Icc q (q + r), y k / (a k : ℝ) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset hnonneg_extra
    have hdyadic := hC (fun k : ℕ => (a k : ℝ)) y q (q + r) hq_one (Nat.le_add_right q r)
      hx_mono
      (by
        intro k hkq hkr
        simpa using (show (0 : ℝ) < (a k : ℝ) by exact_mod_cast ha_pos k))
      (by
        intro k hkq hkr
        dsimp [y]
        exact_mod_cast Nat.zero_le (b (k + 1 - d)))
      (by
        intro k hkq hkr
        dsimp [y]
        have hb := hb_bound (k + 1 - d)
        have hbase_le : ((k + 1 - d : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 1 := by
          exact_mod_cast (by omega : k + 1 - d + 1 ≤ k + 1)
        exact le_trans hb (Real.rpow_le_rpow (by positivity) hbase_le hη_nonneg))
      (by
        intro k hkq hkr
        exact hcase k)
    calc
      ∑ m ∈ Finset.range r, (b (n + m) : ℝ) / (a (n + m + d - 1) : ℝ)
          = ∑ k ∈ Finset.Ico q (q + r), y k / (a k : ℝ) := hrange_eq
      _ ≤ ∑ k ∈ Finset.Icc q (q + r), y k / (a k : ℝ) := hsum_subset
      _ ≤ C * ((Real.log ((fun k : ℕ => (a k : ℝ)) q)) ^ (1 + η)) /
            (fun k : ℕ => (a k : ℝ)) q := hdyadic
      _ = C * ((Real.log (a q : ℝ)) ^ (1 + η)) / (a q : ℝ) := rfl
  have hnonneg : ∀ m : ℕ, 0 ≤ (b (n + m) : ℝ) / (a (n + m + d - 1) : ℝ) := by
    intro m
    positivity
  have hsummable : Summable (fun m : ℕ => (b (n + m) : ℝ) /
      (a (n + m + d - 1) : ℝ)) :=
    summable_of_sum_range_le hnonneg hfinite
  exact ⟨hsummable, hsummable.tsum_le_of_sum_range_le hfinite⟩

@[blueprint "lem:weighted-tail-case-exponential-sequence-scaled-tail-bound"
  (statement := /-- Under the first-window bound $K/W_n\le A$, the infinite scaled tail beginning at $n$ is bounded by $A a_{n+d-1}$ times the dyadic last-coordinate tail bound. -/)
  (proof := /-- Apply \cref{lem:weighted-tail-case-exponential-sequence-scaled-term-bound} term by term. The majorant is summable by \cref{lem:weighted-tail-case-exponential-sequence-shifted-last-tail-bound}; comparison gives summability of the scaled terms and monotonicity of infinite sums gives the bound. -/)
  (title := /-- Infinite scaled exponential-tail bound -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_exponential_sequence_scaled_tail_bound
    (d : ℕ) (w a b : ℕ → ℕ) (η C : ℝ) (K n : ℕ) (A : ℝ)
    (hd : 0 < d)
    (hη_nonneg : 0 ≤ η)
    (hn : 1 ≤ n + d - 1)
    (hwlast : 1 ≤ w (d - 1))
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b)
    (ha_mono : Monotone a)
    (hb_bound : ∀ s : ℕ, (b s : ℝ) ≤ ((s : ℝ) + 1) ^ η)
    (hcase : exponential_sequence_case a)
    (hA_nonneg : 0 ≤ A)
    (hfirst : (K : ℝ) / (weighted_window_product d w a n : ℝ) ≤ A)
    (hC : ∀ (x y : ℕ → ℝ) (Q R : ℕ),
        1 ≤ Q →
        Q ≤ R →
        Monotone x →
        (∀ k : ℕ, Q ≤ k → k ≤ R → 0 < x k) →
        (∀ k : ℕ, Q ≤ k → k ≤ R → 0 ≤ y k) →
        (∀ k : ℕ, Q ≤ k → k ≤ R → y k ≤ ((k : ℝ) + 1) ^ η) →
        (∀ k : ℕ, Q ≤ k → k ≤ R → Real.exp (k : ℝ) ≤ x k) →
        ∑ k ∈ Finset.Icc Q R, y k / x k ≤
          C * ((Real.log (x Q)) ^ (1 + η)) / x Q) :
    (K : ℝ) * (∑' m : ℕ, weighted_reciprocal_term d w a b (n + m)) ≤
      A * (a (n + d - 1) : ℝ) *
        (C * ((Real.log (a (n + d - 1) : ℝ)) ^ (1 + η)) /
          (a (n + d - 1) : ℝ)) := by
  let g : ℕ → ℝ := fun m => (b (n + m) : ℝ) / (a (n + m + d - 1) : ℝ)
  obtain ⟨hg_summable, hg_bound⟩ :=
    weighted_tail_case_exponential_sequence_shifted_last_tail_bound d a b η C n
      hd hη_nonneg hn ha_pos ha_mono hb_bound hcase hC
  have hlast_pos : 0 < (a (n + d - 1) : ℝ) := by
    exact_mod_cast ha_pos (n + d - 1)
  have hconst_nonneg : 0 ≤ A * (a (n + d - 1) : ℝ) := by positivity
  have hmajor_summable : Summable (fun m : ℕ => A * (a (n + d - 1) : ℝ) * g m) := by
    exact hg_summable.mul_left (A * (a (n + d - 1) : ℝ))
  have hf_nonneg : ∀ m : ℕ, 0 ≤ (K : ℝ) * weighted_reciprocal_term d w a b (n + m) := by
    intro m
    unfold weighted_reciprocal_term
    positivity
  have hpoint : ∀ m : ℕ,
      (K : ℝ) * weighted_reciprocal_term d w a b (n + m) ≤
        A * (a (n + d - 1) : ℝ) * g m := by
    intro m
    simpa [g, mul_assoc] using
      weighted_tail_case_exponential_sequence_scaled_term_bound d w a b K n m A
        hd hwlast ha_pos hb_pos ha_mono hA_nonneg hfirst
  have hf_summable : Summable (fun m : ℕ => (K : ℝ) * weighted_reciprocal_term d w a b (n + m)) := by
    exact Summable.of_nonneg_of_le hf_nonneg hpoint hmajor_summable
  have htsum_le :
      (∑' m : ℕ, (K : ℝ) * weighted_reciprocal_term d w a b (n + m)) ≤
        ∑' m : ℕ, A * (a (n + d - 1) : ℝ) * g m := by
    exact hf_summable.tsum_le_tsum hpoint hmajor_summable
  calc
    (K : ℝ) * (∑' m : ℕ, weighted_reciprocal_term d w a b (n + m))
        = ∑' m : ℕ, (K : ℝ) * weighted_reciprocal_term d w a b (n + m) := by
          rw [tsum_mul_left]
    _ ≤ ∑' m : ℕ, A * (a (n + d - 1) : ℝ) * g m := htsum_le
    _ = A * (a (n + d - 1) : ℝ) * (∑' m : ℕ, g m) := by
          rw [tsum_mul_left]
    _ ≤ A * (a (n + d - 1) : ℝ) *
        (C * ((Real.log (a (n + d - 1) : ℝ)) ^ (1 + η)) /
          (a (n + d - 1) : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hg_bound hconst_nonneg

@[blueprint "lem:weighted-tail-case-exponential-sequence-quadratic-square-eventually-le-exp"
  (statement := /-- If $c>1$, then $((Q+1)^2+1)^2\le c^{Q+1}$ for all sufficiently large $Q$. -/)
  (proof := /-- This is the standard polynomial-versus-exponential estimate from $((Q+1)^4/c^{Q+1})\to0$; for large $Q$, the additional lower-order terms in $((Q+1)^2+1)^2$ are bounded by $(Q+1)^4$. -/)
  (title := /-- Exponential domination of the quadratic square -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_exponential_sequence_quadratic_square_eventually_le_exp
    (c : ℝ) (hc : 1 < c) :
    ∀ᶠ Q : ℕ in atTop,
      ((((Q : ℝ) + 1) ^ 2 + 1) ^ 2 ≤ c ^ (Q + 1)) := by
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 / c ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 4 hc
  have hsixteen_pos : (0 : ℝ) < 1 / 16 := by norm_num
  have hsmall : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 4 / c ^ n ≤ 1 / 16 :=
    htend.eventually_le_const hsixteen_pos
  have hshift : ∀ᶠ Q : ℕ in atTop, ((Q + 1 : ℕ) : ℝ) ^ 4 / c ^ (Q + 1) ≤ 1 / 16 :=
    (tendsto_add_atTop_nat 1).eventually hsmall
  filter_upwards [hshift, eventually_ge_atTop 2] with Q hsmallQ hQ
  have hcpos : 0 < c := lt_trans zero_lt_one hc
  have hcpow_pos : 0 < c ^ (Q + 1) := pow_pos hcpos (Q + 1)
  have hpoly_nonneg : 0 ≤ ((Q : ℝ) + 1) ^ 4 := by positivity
  have hpoly_le_exp : 16 * ((Q : ℝ) + 1) ^ 4 ≤ c ^ (Q + 1) := by
    have hmul := mul_le_mul_of_nonneg_right hsmallQ hcpow_pos.le
    field_simp [hcpow_pos.ne'] at hmul
    simpa [Nat.cast_add, Nat.cast_one, mul_comm, mul_left_comm, mul_assoc] using hmul
  have hQreal : 2 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hquad_le : ((((Q : ℝ) + 1) ^ 2 + 1) ^ 2) ≤ 16 * ((Q : ℝ) + 1) ^ 4 := by
    nlinarith [sq_nonneg (((Q : ℝ) + 1) ^ 2 - 1), sq_nonneg ((Q : ℝ) + 1), hQreal]
  exact le_trans hquad_le hpoly_le_exp

@[blueprint "lem:weighted-tail-case-exponential-sequence-log-loss-eventually-small"
  (statement := /-- Fix $\eta\ge0$ and $C>0$. Along indices for which $D_Q^2\le c^{Q+1}\le L$, with $D_Q=((Q+1)^2+1)$, the quantity $C L^{1+\eta}e^{-L/D_Q}$ is eventually smaller than any prescribed $\varepsilon>0$. -/)
  (proof := /-- Put $x=L/D_Q$. The hypotheses give $D_Q\le x$, hence $L=D_Qx\le x^2$. Therefore $L^{1+\eta}e^{-L/D_Q}\le x^{2(1+\eta)}e^{-x}$. The latter tends to zero by the standard exponential-dominates-power estimate. -/)
  (title := /-- Exponential local loss dominates logarithmic factors -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_exponential_sequence_log_loss_eventually_small
    (η C c : ℝ)
    (hη_nonneg : 0 ≤ η)
    (hC_pos : 0 < C)
    (hc : 1 < c) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ Q : ℕ in atTop,
        ∀ L : ℝ,
          0 ≤ L →
          ((((Q : ℝ) + 1) ^ 2 + 1) ^ 2 ≤ c ^ (Q + 1)) →
          c ^ (Q + 1) ≤ L →
          C * (L ^ (1 + η)) * Real.exp (-(L / ((((Q : ℝ) + 1) ^ 2 + 1)))) < ε := by
  intro ε hε
  let p : ℝ := 1 + η
  have hp_nonneg : 0 ≤ p := by dsimp [p]; linarith
  have htend_base : Tendsto (fun x : ℝ => x ^ (2 * p) * Real.exp (-(1 : ℝ) * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * p) 1 zero_lt_one
  have htend : Tendsto (fun x : ℝ => C * (x ^ (2 * p) * Real.exp (-x))) atTop (𝓝 0) := by
    simpa [mul_assoc] using htend_base.const_mul C
  have hsmall_eventually : ∀ᶠ x : ℝ in atTop,
      C * (x ^ (2 * p) * Real.exp (-x)) < ε :=
    htend.eventually_lt_const hε
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hsmall_eventually
  have hB_eventually : ∀ᶠ Q : ℕ in atTop, B ≤ (((Q : ℝ) + 1) ^ 2 + 1) := by
    have htD : Tendsto (fun Q : ℕ => (((Q : ℝ) + 1) ^ 2 + 1) : ℕ → ℝ) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop 1] with Q hQ
      nlinarith [sq_nonneg ((Q : ℝ) + 1)]
    exact htD.eventually_ge_atTop B
  filter_upwards [hB_eventually] with Q hQB L hL_nonneg hDsq hL_lower
  let D : ℝ := (((Q : ℝ) + 1) ^ 2 + 1)
  let x : ℝ := L / D
  have hD_pos : 0 < D := by
    dsimp [D]
    positivity
  have hcpow_nonneg : 0 ≤ c ^ (Q + 1) := by positivity
  have hD_nonneg : 0 ≤ D := le_of_lt hD_pos
  have hDsq' : D * D ≤ c ^ (Q + 1) := by
    simpa [D, sq] using hDsq
  have hD_le_x : D ≤ x := by
    dsimp [x]
    exact (le_div_iff₀ hD_pos).2 (le_trans hDsq' hL_lower)
  have hx_pos : 0 < x := lt_of_lt_of_le hD_pos hD_le_x
  have hx_ge_B : B ≤ x := le_trans hQB hD_le_x
  have hsmall_x : C * (x ^ (2 * p) * Real.exp (-x)) < ε := hB x hx_ge_B
  have hL_eq : L = D * x := by
    dsimp [x]
    field_simp [hD_pos.ne']
  have hL_le_xsq : L ≤ x * x := by
    rw [hL_eq]
    exact mul_le_mul_of_nonneg_right hD_le_x (le_of_lt hx_pos)
  have hLpow_le : L ^ p ≤ (x * x) ^ p := by
    exact Real.rpow_le_rpow hL_nonneg hL_le_xsq hp_nonneg
  have hxx_eq : (x * x) ^ p = x ^ (2 * p) := by
    rw [Real.mul_rpow (le_of_lt hx_pos) (le_of_lt hx_pos)]
    rw [← Real.rpow_add hx_pos]
    congr 1
    ring
  have hexp_eq : Real.exp (-(L / D)) = Real.exp (-x) := by rfl
  have hmain_le : C * (L ^ p) * Real.exp (-(L / D)) ≤
      C * (x ^ (2 * p) * Real.exp (-x)) := by
    have hexp_nonneg : 0 ≤ Real.exp (-(L / D)) := le_of_lt (Real.exp_pos _)
    have hpow_le : L ^ p ≤ x ^ (2 * p) := by simpa [hxx_eq] using hLpow_le
    nlinarith [mul_le_mul_of_nonneg_left hpow_le hC_pos.le, hexp_nonneg, Real.exp_pos (-(L / D))]
  dsimp [p, D] at hmain_le ⊢
  exact lt_of_le_of_lt hmain_le hsmall_x

@[blueprint "lem:weighted-tail-case-exponential-sequence"
  (statement := /-- Assume the weighted irrationality hypotheses for $d,w,W,c,a,b,\eta,\tau$: $d>0$, $w_{d-1}\ge1$, $W$ is the maximum of the first $d$ weights, $c>1$ is the unique positive root of the weighted root polynomial, $a$ and $b$ are positive, $a$ is non-decreasing, $0<\eta<\tau$, $b_n\le(n+1)^\eta$, $(n+1)^{1+\tau}\le\prod_{j<d}a_{n+j}^{w_j}$, and the root-scale limsup of $a$ at $c$ is infinite. If $e^n\le a_n$ for every $n$, then the sequence $(\prod_{k<N+d}a_k^W)\sum_{m\ge0} b_{N+1+m}/\prod_{j<d}a_{N+1+m+j}^{w_j}$ has zero limit inferior along $\mathbb N$: for every $\varepsilon>0$ it is $<\varepsilon$ for arbitrarily large $N$. -/)
  (proof := /-- Choose the constant in the dyadic estimate from \cref{lem:dyadic-tail-exponential-bound}. The root-scale limsup hypothesis gives arbitrarily large scaled logarithms by \cref{lem:weighted-tail-case-exponential-sequence-root-scaled-log-frequently}, and \cref{lem:weighted-tail-case-exponential-sequence-frequently-good-peaks} supplies arbitrarily large peak indices $Q$ with $\log(a_{Q+1})/c^{Q+1}\ge1$. Intersect these peaks with the eventual estimates from \cref{lem:weighted-tail-case-exponential-sequence-quadratic-square-eventually-le-exp} and \cref{lem:weighted-tail-case-exponential-sequence-log-loss-eventually-small}. At such a peak, \cref{lem:weighted-tail-case-exponential-sequence-first-window-bound} gives the first-window loss, and \cref{lem:weighted-tail-case-exponential-sequence-scaled-tail-bound} bounds the whole infinite tail by the logarithmic factor times this loss. The final eventual estimate makes this bound smaller than the prescribed $\varepsilon$, giving the required frequent zero-liminf inequality. -/)
  (title := /-- Tail estimate in the exponential case -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_exponential_sequence (d : ℕ) (w : ℕ → ℕ) (W : ℕ)
    (c : ℝ) (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ)
    (hcase : exponential_sequence_case a) :
    has_zero_liminf_at_top
      (fun N : ℕ => (denominator_clearing_factor d W a N : ℝ) * weighted_tail d w a b N) := by
  rcases h with ⟨hd, hwlast, hW, hc, hroot, _, ha_pos, hb_pos, ha_mono,
    hη_pos, _, hb_bound, _, hlim⟩
  rcases dyadic_tail_exponential_bound η hη_pos.le with ⟨C, hC_pos, hC⟩
  have hμfreq : ∀ M : ℝ,
      Filter.Frequently (fun n : ℕ => M ≤ root_scaled_log a c n) atTop :=
    weighted_tail_case_exponential_sequence_root_scaled_log_frequently a c hc ha_pos hlim
  have hpeaks : Filter.Frequently
      (fun Q : ℕ => is_peak_for (root_scaled_log a c) delta_sequence Q ∧
        1 ≤ root_scaled_log a c (Q + 1)) atTop :=
    weighted_tail_case_exponential_sequence_frequently_good_peaks (root_scaled_log a c) hμfreq
  intro ε hε
  have hdecay := weighted_tail_case_exponential_sequence_log_loss_eventually_small
    η C c hη_pos.le hC_pos hc ε hε
  have hquad := weighted_tail_case_exponential_sequence_quadratic_square_eventually_le_exp c hc
  have hgood : Filter.Frequently
      (fun Q : ℕ =>
        (is_peak_for (root_scaled_log a c) delta_sequence Q ∧
          1 ≤ root_scaled_log a c (Q + 1)) ∧
        (∀ L : ℝ,
          0 ≤ L →
          ((((Q : ℝ) + 1) ^ 2 + 1) ^ 2 ≤ c ^ (Q + 1)) →
          c ^ (Q + 1) ≤ L →
          C * (L ^ (1 + η)) * Real.exp (-(L / ((((Q : ℝ) + 1) ^ 2 + 1)))) < ε) ∧
        ((((Q : ℝ) + 1) ^ 2 + 1) ^ 2 ≤ c ^ (Q + 1))) atTop := by
    simpa [and_assoc] using (hpeaks.and_eventually hdecay).and_eventually hquad
  rw [Filter.frequently_atTop]
  intro N₀
  rcases hgood.forall_exists_of_atTop (N₀ + d + 1) with
    ⟨Q, hQ_large, ⟨⟨hpeak, hμ_one⟩, hdecayQ, hquadQ⟩⟩
  let N : ℕ := Q + 1 - d
  refine ⟨N, ?_, ?_⟩
  · dsimp [N]
    omega
  · let n : ℕ := Q + 2 - d
    let A : ℝ := (a (Q + 1) : ℝ) ^ (-(1 : ℝ) / ((((Q : ℝ) + 1) ^ 2) + 1))
    have hQd : d ≤ Q + 1 := by omega
    have hn_last : n + d - 1 = Q + 1 := by
      dsimp [n]
      omega
    have hN_succ : N + 1 = n := by
      dsimp [N, n]
      omega
    have hfirst :
        (denominator_clearing_factor d W a N : ℝ) /
            (weighted_window_product d w a n : ℝ) ≤ A := by
      dsimp [N, n, A]
      exact weighted_tail_case_exponential_sequence_first_window_bound d w W c a Q
        hd hQd hW hwlast hc hroot ha_pos hpeak
    have hA_nonneg : 0 ≤ A := by
      dsimp [A]
      positivity
    have hn_one : 1 ≤ n + d - 1 := by
      rw [hn_last]
      omega
    have htail_bound := weighted_tail_case_exponential_sequence_scaled_tail_bound
      d w a b η C (denominator_clearing_factor d W a N) n A
      hd hη_pos.le hn_one hwlast ha_pos hb_pos ha_mono hb_bound hcase hA_nonneg hfirst hC
    have htail_eq : weighted_tail d w a b N =
        ∑' m : ℕ, weighted_reciprocal_term d w a b (n + m) := by
      unfold weighted_tail
      congr
      ext m
      rw [hN_succ]
    have hscaled_le :
        (denominator_clearing_factor d W a N : ℝ) * weighted_tail d w a b N ≤
          A * (a (n + d - 1) : ℝ) *
            (C * ((Real.log (a (n + d - 1) : ℝ)) ^ (1 + η)) /
              (a (n + d - 1) : ℝ)) := by
      rw [htail_eq]
      exact htail_bound
    have haQ_pos : 0 < (a (Q + 1) : ℝ) := by
      exact_mod_cast ha_pos (Q + 1)
    have haQ_ne : (a (Q + 1) : ℝ) ≠ 0 := ne_of_gt haQ_pos
    let D : ℝ := (((Q : ℝ) + 1) ^ 2 + 1)
    let L : ℝ := Real.log (a (Q + 1) : ℝ)
    have hD_pos : 0 < D := by
      dsimp [D]
      positivity
    have hA_eq : A = Real.exp (-(L / D)) := by
      dsimp [A, L, D]
      rw [Real.rpow_def_of_pos haQ_pos]
      congr 1
      field_simp [hD_pos.ne']
    have hL_nonneg : 0 ≤ L := by
      dsimp [L]
      have hone : (1 : ℝ) ≤ (a (Q + 1) : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (ha_pos (Q + 1)))
      exact Real.log_nonneg hone
    have hc_pow_pos : 0 < c ^ (Q + 1) := by
      exact pow_pos (lt_trans zero_lt_one hc) (Q + 1)
    have hL_lower : c ^ (Q + 1) ≤ L := by
      unfold root_scaled_log at hμ_one
      have hmul := (le_div_iff₀ hc_pow_pos).1 hμ_one
      simpa [L, one_mul] using hmul
    have hsmall : C * (L ^ (1 + η)) * Real.exp (-(L / D)) < ε :=
      hdecayQ L hL_nonneg (by simpa [D] using hquadQ) hL_lower
    have hrhs_lt : A * (a (n + d - 1) : ℝ) *
            (C * ((Real.log (a (n + d - 1) : ℝ)) ^ (1 + η)) /
              (a (n + d - 1) : ℝ)) < ε := by
      rw [hn_last]
      rw [hA_eq]
      field_simp [haQ_ne]
      simpa [L, D, mul_comm, mul_left_comm, mul_assoc] using hsmall
    exact lt_of_le_of_lt hscaled_le hrhs_lt

@[blueprint "lem:weighted-tail-case-mixed-eventual-window-growth"
  (statement := /-- Assume \cref{def:weighted-irrationality-hypotheses} for the data $d,\mathbf w,W,c,a,b,\eta,\tau$, and assume the mixed case of \cref{def:mixed-sequence-case}. For every positive integer $M$ such that
  \[
    {1\over M}\le {1\over 2}\,{\tau-\eta\over 1+\tau},
  \]
  there is an index $N_0$ such that, for every $N\ge N_0$, the next weighted window and the clearing factor satisfy
  \[
    \prod_{j=0}^{d-1} a_{N+1+j}^{w_j}
      <\left(\prod_{k=0}^{N+d-1}a_k^W\right)^M.
  \] -/)
  (proof := /-- Unfold \cref{def:mixed-sequence-case} and \cref{def:large-denominator-case}. The mixed-case hypothesis contains the negation of the assertion that such an $M$ gives frequently many indices with $D_N^M\le x_{N+1}$. In a linear order, failure of that frequent event is precisely eventual strict failure of the inequality, namely $x_{N+1}<D_N^M$. -/)
  (title := /-- Eventual smallness of next windows in the mixed case -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_eventual_window_growth (d : ℕ) (w : ℕ → ℕ) (W : ℕ)
    (c : ℝ) (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ)
    (hcase : mixed_sequence_case d w W a η τ) :
    ∀ M : ℕ, 0 < M →
      (1 : ℝ) / (M : ℝ) ≤ polynomial_tail_exponent η τ / 2 →
        ∀ᶠ N : ℕ in atTop,
          (weighted_window_product d w a (N + 1) : ℝ) <
            ((denominator_clearing_factor d W a N : ℝ) ^ M) := by
  intro M hM hM_bound
  rcases hcase with ⟨hnot_large, _⟩
  have hnot_frequently :
      ¬ Filter.Frequently
        (fun N : ℕ =>
          ((denominator_clearing_factor d W a N : ℝ) ^ M ≤
            (weighted_window_product d w a (N + 1) : ℝ))) atTop := by
    intro hfrequently
    exact hnot_large ⟨M, hM, hM_bound, hfrequently⟩
  rw [Filter.not_frequently] at hnot_frequently
  exact hnot_frequently.mono fun N hN => not_le.mp hN

@[blueprint "lem:weighted-tail-case-mixed-last-exponential-failure"
  (statement := /-- Under the weighted irrationality hypotheses and the mixed case, for arbitrarily large natural numbers $R$, the index $R$ is a peak for the sequence $\mu_n=\log(a_n)/c^n$ with auxiliary sequence $\delta_n=1/(n+1)^2$, one has $\mu_{R+1}\ge 1$, and there exists $P\le R$ such that $a_P<e^P$ and $a_n\ge e^n$ for every natural number $n$ with $P<n\le R+1$. -/)
  (proof := /-- The root-scale limsup clause in \cref{def:weighted-irrationality-hypotheses} gives arbitrarily large lower bounds for \cref{def:root-scaled-log} by \cref{lem:weighted-tail-case-exponential-sequence-root-scaled-log-frequently}. Applying \cref{lem:weighted-tail-case-exponential-sequence-frequently-good-peaks} gives arbitrarily large peak indices $R$ with $\mu_{R+1}\ge1$; for sufficiently large such $R$, the definition of \cref{def:root-scaled-log} and the inequality $c>1$ contained in \cref{def:weighted-irrationality-hypotheses} imply $a_{R+1}\ge e^{R+1}$. The second clause of \cref{def:mixed-sequence-case} gives failures of the exponential lower bound arbitrarily far out. After fixing one such failure below the chosen peak, take $P$ to be the largest failure with $P\le R$. Maximality gives $a_n\ge e^n$ for every $P<n\le R$, and the preceding peak-height estimate gives the same conclusion at $n=R+1$. If $P=R$, the quantified interval $P<n\le R+1$ contains only the terminal index $R+1$. -/)
  (title := /-- Last exponential failure at or before a large peak -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_last_exponential_failure (d : ℕ) (w : ℕ → ℕ) (W : ℕ)
    (c : ℝ) (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ)
    (hcase : mixed_sequence_case d w W a η τ) :
    Filter.Frequently
      (fun R : ℕ =>
          is_peak_for (root_scaled_log a c) delta_sequence R ∧
          1 ≤ root_scaled_log a c (R + 1) ∧
          ∃ P : ℕ, P ≤ R ∧
            (a P : ℝ) < Real.exp (P : ℝ) ∧
            (∀ n : ℕ, P < n → n ≤ R + 1 →
              Real.exp (n : ℝ) ≤ (a n : ℝ)))
      atTop := by
  rcases h with ⟨_, _, _, hc, _, _, ha_pos, _, _, _, _, _, _, hlim⟩
  rcases hcase with ⟨_, hfail_freq⟩
  have hμfreq : ∀ M : ℝ,
      Filter.Frequently (fun n : ℕ => M ≤ root_scaled_log a c n) atTop :=
    weighted_tail_case_exponential_sequence_root_scaled_log_frequently a c hc ha_pos hlim
  have hpeaks : Filter.Frequently
      (fun R : ℕ => is_peak_for (root_scaled_log a c) delta_sequence R ∧
        1 ≤ root_scaled_log a c (R + 1)) atTop :=
    weighted_tail_case_exponential_sequence_frequently_good_peaks (root_scaled_log a c) hμfreq
  have hlinear : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ c ^ n := by
    have hsmall : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 : ℕ) / c ^ n ≤ 1 :=
      (tendsto_pow_const_div_const_pow_of_one_lt 1 hc).eventually_le_const zero_lt_one
    filter_upwards [hsmall] with n hn
    have hc_pos : 0 < c := lt_trans zero_lt_one hc
    have hden_pos : 0 < c ^ n := pow_pos hc_pos n
    have hmul := mul_le_mul_of_nonneg_right hn hden_pos.le
    field_simp [hden_pos.ne'] at hmul
    simpa using hmul
  have hterminal_linear : ∀ᶠ R : ℕ in atTop,
      (((R + 1 : ℕ) : ℝ) ≤ c ^ (R + 1)) := by
    simpa using (tendsto_add_atTop_nat 1).eventually hlinear
  have hgood : Filter.Frequently
      (fun R : ℕ =>
        (is_peak_for (root_scaled_log a c) delta_sequence R ∧
          1 ≤ root_scaled_log a c (R + 1)) ∧
        (((R + 1 : ℕ) : ℝ) ≤ c ^ (R + 1))) atTop :=
    hpeaks.and_eventually hterminal_linear
  rw [Filter.frequently_atTop]
  intro N
  rcases hfail_freq.forall_exists_of_atTop N with ⟨p₀, hp₀_ge, hp₀_bad⟩
  rcases hgood.forall_exists_of_atTop p₀ with
    ⟨R, hR_ge_p₀, ⟨⟨hpeak, hμ_one⟩, hR_linear⟩⟩
  let Bad : ℕ → Prop := fun n => (a n : ℝ) < Real.exp (n : ℝ)
  let Pbad : ℕ := Nat.findGreatest Bad R
  have hp₀_le_R : p₀ ≤ R := hR_ge_p₀
  have hPbad_le_R : Pbad ≤ R := by
    dsimp [Pbad]
    exact Nat.findGreatest_le (P := Bad) R
  have hPbad_bad : Bad Pbad := by
    dsimp [Pbad]
    exact Nat.findGreatest_spec (P := Bad) hp₀_le_R hp₀_bad
  have hmax : ∀ ⦃n : ℕ⦄, Pbad < n → n ≤ R → ¬ Bad n := by
    exact ((Nat.findGreatest_eq_iff (P := Bad) (k := R) (m := Pbad)).1 (by rfl)).2.2
  have hterminal_good : Real.exp (((R + 1 : ℕ) : ℝ)) ≤ (a (R + 1) : ℝ) := by
    have hc_pos : 0 < c := lt_trans zero_lt_one hc
    have hcpow_pos : 0 < c ^ (R + 1) := pow_pos hc_pos (R + 1)
    have haR_pos : 0 < (a (R + 1) : ℝ) := by
      exact_mod_cast ha_pos (R + 1)
    have hpow_le_log : c ^ (R + 1) ≤ Real.log (a (R + 1) : ℝ) := by
      unfold root_scaled_log at hμ_one
      have hmul := (le_div_iff₀ hcpow_pos).1 hμ_one
      simpa using hmul
    exact (Real.le_log_iff_exp_le haR_pos).1 (le_trans hR_linear hpow_le_log)
  refine ⟨R, le_trans hp₀_ge hR_ge_p₀, hpeak, hμ_one, Pbad, hPbad_le_R, hPbad_bad, ?_⟩
  intro n hPbad_lt hn_le
  by_cases hnR : n ≤ R
  · have hnot_bad : ¬ Bad n := hmax hPbad_lt hnR
    exact not_lt.mp hnot_bad
  · have hn_eq : n = R + 1 := by omega
    simpa [hn_eq] using hterminal_good

@[blueprint "lem:weighted-tail-case-mixed-delta-product-bounded"
  (statement := /-- The partial products $\prod_{i<n}(1+\delta_i)$ are bounded above by a constant at least $1$. -/)
  (proof := /-- Since $\sum_i\delta_i$ is summable by \cref{lem:weighted-tail-case-exponential-sequence-delta-summable}, the infinite product $\prod_i(1+\delta_i)$ converges. Hence the sequence of finite partial products is bounded above; enlarging the bound by $1$ gives the required constant. -/)
  (title := /-- Bounded delta products for the mixed envelope -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_delta_product_bounded :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ n : ℕ, (∏ i ∈ Finset.range n, (1 + delta_sequence i)) ≤ C := by
  let f : ℕ → ℝ := fun i => 1 + delta_sequence i
  have hmult : Multipliable f := by
    dsimp [f]
    exact Real.multipliable_one_add_of_summable
      weighted_tail_case_exponential_sequence_delta_summable
  let Q : ℕ → ℝ := fun n => ∏ i ∈ Finset.range n, f i
  obtain ⟨C₀, hC₀⟩ : BddAbove (Set.range Q) :=
    hmult.tendsto_prod_tprod_nat.bddAbove_range
  refine ⟨max 1 C₀, le_max_left _ _, ?_⟩
  intro n
  exact le_trans (hC₀ (Set.mem_range_self n)) (le_max_right _ _)

@[blueprint "lem:weighted-tail-case-mixed-local-peak-from-seed"
  (statement := /-- Let $\mu:\mathbb N\to\mathbb R$. Suppose $P<s\le R$, the values of $\mu$ on $[P,s]$ are bounded by $B\ge1$, the partial products $\prod_{i<n}(1+\delta_i)$ are bounded by $C$, and $R$ is a local peak relative to $[P,R]$ with $\mu_{R+1}\ge1$. Then there is an index $Q$ with $P<Q\le R$ such that $Q$ is a local peak relative to $[P,Q]$, $\mu_{Q+1}\ge1$, and $\mu_k\le BC$ for every $P\le k\le Q$. -/)
  (proof := /-- Take the least $Q$ in $[P+1,R]$ which is a local peak relative to $[P,Q]$ and satisfies $\mu_{Q+1}\ge1$; the endpoint $R$ exists by hypothesis. Before this first good peak, if the step from $m$ to $m+1$ is not a good peak, then either $\mu_{m+1}<1$ or the local-peak inequality fails and some earlier value controls $\mu_{m+1}$ up to the factor $1+\delta_m$. Strong induction gives $\mu_n\le B\prod_{i<n}(1+\delta_i)$ up to $Q$, and the assumed product bound gives $\mu_n\le BC$. -/)
  (title := /-- Local peak from a bounded seed interval -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_local_peak_from_seed (μ : ℕ → ℝ)
    (P R s : ℕ) (B C : ℝ)
    (hPs : P < s)
    (hsR : s ≤ R)
    (hB : 1 ≤ B)
    (hC : ∀ n : ℕ, (∏ i ∈ Finset.range n, (1 + delta_sequence i)) ≤ C)
    (hseed : ∀ k : ℕ, P ≤ k → k ≤ s → μ k ≤ B)
    (hRpeak : ∀ k : ℕ, P ≤ k → k ≤ R →
      (1 + delta_sequence R) * μ k < μ (R + 1))
    (hRone : 1 ≤ μ (R + 1)) :
    ∃ Q : ℕ, P < Q ∧ Q ≤ R ∧
      (∀ k : ℕ, P ≤ k → k ≤ Q → μ k ≤ B * C) ∧
      (∀ k : ℕ, P ≤ k → k ≤ Q →
        (1 + delta_sequence Q) * μ k < μ (Q + 1)) ∧
      1 ≤ μ (Q + 1) := by
  classical
  let f : ℕ → ℝ := fun i => 1 + delta_sequence i
  let Prod : ℕ → ℝ := fun n => ∏ i ∈ Finset.range n, f i
  have hf_one : ∀ i : ℕ, 1 ≤ f i := by
    intro i
    dsimp [f]
    have hδ_nonneg : 0 ≤ delta_sequence i := by
      unfold delta_sequence
      positivity
    linarith
  have hf_nonneg : ∀ i : ℕ, 0 ≤ f i := by
    intro i
    exact le_trans zero_le_one (hf_one i)
  have hProd_one : ∀ n : ℕ, 1 ≤ Prod n := by
    intro n
    dsimp [Prod]
    exact Finset.one_le_prod (Finset.range n) (fun i => hf_one i)
  have hProd_succ : ∀ n : ℕ, Prod (n + 1) = Prod n * f n := by
    intro n
    dsimp [Prod]
    rw [Finset.prod_range_succ]
  have hProd_mono : Monotone Prod := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hProd_succ]
    exact le_mul_of_one_le_right (le_trans zero_le_one (hProd_one n)) (hf_one n)
  let Good : ℕ → Prop := fun q =>
    P < q ∧ q ≤ R ∧
      (∀ k : ℕ, P ≤ k → k ≤ q → (1 + delta_sequence q) * μ k < μ (q + 1)) ∧
      1 ≤ μ (q + 1)
  have hRgood : Good R := by
    refine ⟨Nat.lt_of_lt_of_le hPs hsR, le_rfl, ?_, hRone⟩
    intro k hkP hkR
    exact hRpeak k hkP hkR
  let Q : ℕ := Nat.find ⟨R, hRgood⟩
  have hQgood : Good Q := Nat.find_spec ⟨R, hRgood⟩
  have hQmin : ∀ q : ℕ, q < Q → ¬ Good q := by
    intro q hq hgood
    exact Nat.find_min ⟨R, hRgood⟩ hq hgood
  rcases hQgood with ⟨hPQ, hQR, hQpeak, hQone⟩
  have hB_nonneg : 0 ≤ B := le_trans zero_le_one hB
  have hC_ge_one : 1 ≤ C := by
    simpa [f, Prod] using hC 0
  have hBC_ge_one : 1 ≤ B * C := by
    nlinarith [mul_le_mul hB hC_ge_one zero_le_one hB_nonneg]
  have hμ_prod : ∀ n : ℕ, P ≤ n → n ≤ Q → μ n ≤ B * Prod n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro hnP hnQ
        by_cases hns : n ≤ s
        · calc
            μ n ≤ B := hseed n hnP hns
            _ = B * 1 := by ring
            _ ≤ B * Prod n := mul_le_mul_of_nonneg_left (hProd_one n) hB_nonneg
        · have hsn : s < n := Nat.lt_of_not_ge hns
          have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le s) hsn
          let m : ℕ := n.pred
          have hm_succ : m + 1 = n := Nat.succ_pred_eq_of_pos hn_pos
          have hm_lt_n : m < n := Nat.pred_lt_self hn_pos
          have hsm : s ≤ m := by
            exact Nat.le_pred_of_lt hsn
          have hPm_lt : P < m := Nat.lt_of_lt_of_le hPs hsm
          have hm_lt_Q : m < Q := Nat.lt_of_lt_of_le hm_lt_n hnQ
          have hm_le_Q : m ≤ Q := Nat.le_of_lt hm_lt_Q
          have hm_le_R : m ≤ R := le_trans hm_le_Q hQR
          by_cases hlocal : ∀ k : ℕ, P ≤ k → k ≤ m →
              (1 + delta_sequence m) * μ k < μ (m + 1)
          · by_cases hone : 1 ≤ μ (m + 1)
            · have hmgood : Good m := ⟨hPm_lt, hm_le_R, hlocal, hone⟩
              exact False.elim ((hQmin m hm_lt_Q) hmgood)
            · have hlt_one : μ n < 1 := by
                rw [← hm_succ]
                exact lt_of_not_ge hone
              have hBProd_ge_one : 1 ≤ B * Prod n := by
                nlinarith [mul_le_mul hB (hProd_one n) zero_le_one hB_nonneg]
              exact le_trans (le_of_lt hlt_one) hBProd_ge_one
          · push_neg at hlocal
            rcases hlocal with ⟨k, hkP, hkm, hk_step⟩
            have hk_lt_n : k < n := lt_of_le_of_lt hkm hm_lt_n
            have hk_le_Q : k ≤ Q := le_trans hkm hm_le_Q
            have hk_prod : μ k ≤ B * Prod k := ih k hk_lt_n hkP hk_le_Q
            have hk_prod_m : μ k ≤ B * Prod m := by
              exact le_trans hk_prod (mul_le_mul_of_nonneg_left (hProd_mono hkm) hB_nonneg)
            have hfactor_nonneg : 0 ≤ f m := hf_nonneg m
            have hstep : μ n ≤ f m * μ k := by
              rw [← hm_succ]
              simpa [f] using hk_step
            calc
              μ n ≤ f m * μ k := hstep
              _ ≤ f m * (B * Prod m) := mul_le_mul_of_nonneg_left hk_prod_m hfactor_nonneg
              _ = B * Prod n := by
                rw [← hm_succ, hProd_succ]
                ring
  refine ⟨Q, hPQ, hQR, ?_, hQpeak, hQone⟩
  intro k hkP hkQ
  exact le_trans (hμ_prod k hkP hkQ)
    (mul_le_mul_of_nonneg_left (hC k) hB_nonneg)

@[blueprint "lem:weighted-tail-case-mixed-window-controls-next"
  (statement := /-- If $d>0$, $w_{d-1}\ge1$, and $d\le P+1$, then the weighted window beginning at $P+2-d$ dominates the factor $a_{P+1}$. -/)
  (proof := /-- The index $d-1$ belongs to the range defining the window and satisfies $(P+2-d)+(d-1)=P+1$. All factors in the weighted product are at least $1$, and the $d-1$ factor is at least $a_{P+1}$ because its exponent is at least $1$. -/)
  (title := /-- Window domination of the next denominator -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_window_controls_next (d : ℕ) (w a : ℕ → ℕ) (P : ℕ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (ha_pos : positive_nat_seq a)
    (hPd : d ≤ P + 1) :
    (a (P + 1) : ℝ) ≤ (weighted_window_product d w a (P + 2 - d) : ℝ) := by
  have hidx : P + 2 - d + (d - 1) = P + 1 := by omega
  have hj : d - 1 ∈ Finset.range d := by
    simp
    omega
  have hnat : a (P + 1) ≤ weighted_window_product d w a (P + 2 - d) := by
    unfold weighted_window_product
    have hfactor_one : ∀ j ∈ Finset.range d,
        1 ≤ (a (P + 2 - d + j)) ^ w j := by
      intro j hj
      exact Nat.one_le_pow (w j) (a (P + 2 - d + j)) (ha_pos (P + 2 - d + j))
    have hsingle := Finset.single_le_prod' hfactor_one hj
    have hwlast_pos : w (d - 1) ≠ 0 := by omega
    have hpow : a (P + 1) ≤ (a (P + 1)) ^ w (d - 1) :=
      Nat.le_self_pow hwlast_pos (a (P + 1))
    have hsingle' : (a (P + 1)) ^ w (d - 1) ≤
        ∏ j ∈ Finset.range d, (a (P + 2 - d + j)) ^ w j := by
      simpa [hidx] using hsingle
    exact le_trans hpow hsingle'
  exact_mod_cast hnat

@[blueprint "lem:weighted-tail-case-mixed-clearing-factor-before-failure-bound"
  (statement := /-- If $d\le P+1$, $a$ is non-decreasing, and $a_P<e^P$, then the clearing factor at $P+1-d$ is at most $(e^P)^W$ raised to the number of factors $P+1$. -/)
  (proof := /-- Since $(P+1-d)+d=P+1$, the clearing factor is the product over $0\le k<P+1$. Each such $k$ satisfies $k\le P$, so monotonicity gives $a_k\le a_P<e^P$. Raising to the exponent $W$ and multiplying over the $P+1$ factors gives the estimate. -/)
  (title := /-- Clearing factor bound before a failure -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_clearing_factor_before_failure_bound
    (d W : ℕ) (a : ℕ → ℕ) (P : ℕ)
    (ha_mono : Monotone a)
    (hbad : (a P : ℝ) < Real.exp (P : ℝ))
    (hPd : d ≤ P + 1) :
    (denominator_clearing_factor d W a (P + 1 - d) : ℝ) ≤
      ((Real.exp (P : ℝ)) ^ W) ^ (P + 1) := by
  have hrange : P + 1 - d + d = P + 1 := Nat.sub_add_cancel hPd
  calc
    (denominator_clearing_factor d W a (P + 1 - d) : ℝ)
        = ∏ k ∈ Finset.range (P + 1), ((a k : ℝ) ^ W) := by
          simp [denominator_clearing_factor, hrange]
    _ ≤ ∏ k ∈ Finset.range (P + 1), ((Real.exp (P : ℝ)) ^ W) := by
          apply Finset.prod_le_prod
          · intro k hk
            positivity
          · intro k hk
            have hk_le : k ≤ P := by
              simp at hk
              omega
            have hak_le : (a k : ℝ) ≤ (a P : ℝ) := by
              exact_mod_cast ha_mono hk_le
            have hle_exp : (a k : ℝ) ≤ Real.exp (P : ℝ) := le_trans hak_le (le_of_lt hbad)
            exact pow_le_pow_left₀ (by positivity) hle_exp W
    _ = ((Real.exp (P : ℝ)) ^ W) ^ (P + 1) := by simp

@[blueprint "lem:weighted-tail-case-mixed-next-root-scaled-log-le"
  (statement := /-- Under the eventual mixed-case growth inequality at $P+1-d$, a failure $a_P<e^P$ bounds the next scaled logarithm $\mu_{P+1}$ by a fixed multiple of $(P+1)^2/c^{P+1}$. -/)
  (proof := /-- By \cref{lem:weighted-tail-case-mixed-window-controls-next}, the factor $a_{P+1}$ is bounded by the weighted window ending at $P+1$. The growth inequality bounds this window by a power of the clearing factor, and \cref{lem:weighted-tail-case-mixed-clearing-factor-before-failure-bound} bounds that clearing factor by $((e^P)^W)^{P+1}$. Taking logarithms and dividing by $c^{P+1}$ gives the stated polynomial-over-exponential estimate. -/)
  (title := /-- Next scaled logarithm after a failure -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_next_root_scaled_log_le
    (d : ℕ) (w : ℕ → ℕ) (W M : ℕ) (c : ℝ) (a : ℕ → ℕ) (P : ℕ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (hc : 1 < c)
    (hM : 0 < M)
    (hbad : (a P : ℝ) < Real.exp (P : ℝ))
    (hPd : d ≤ P + 1)
    (hgrowth : (weighted_window_product d w a (P + 2 - d) : ℝ) <
      ((denominator_clearing_factor d W a (P + 1 - d) : ℝ) ^ M)) :
    root_scaled_log a c (P + 1) ≤
      ((M : ℝ) * (W : ℝ)) * (((P + 1 : ℕ) : ℝ) ^ 2 / c ^ (P + 1)) := by
  have hc_pos : 0 < c := lt_trans zero_lt_one hc
  have hcpow_pos : 0 < c ^ (P + 1) := pow_pos hc_pos (P + 1)
  have ha_next_pos : 0 < (a (P + 1) : ℝ) := by exact_mod_cast ha_pos (P + 1)
  let E : ℝ := ((Real.exp (P : ℝ)) ^ W) ^ (P + 1)
  have hE_pos : 0 < E := by
    dsimp [E]
    positivity
  have hwindow : (a (P + 1) : ℝ) ≤
      (weighted_window_product d w a (P + 2 - d) : ℝ) :=
    weighted_tail_case_mixed_window_controls_next d w a P hd hwlast ha_pos hPd
  have hD_le : (denominator_clearing_factor d W a (P + 1 - d) : ℝ) ≤ E := by
    dsimp [E]
    exact weighted_tail_case_mixed_clearing_factor_before_failure_bound d W a P
      ha_mono hbad hPd
  have hD_nonneg : 0 ≤ (denominator_clearing_factor d W a (P + 1 - d) : ℝ) := by positivity
  have hpow_le : ((denominator_clearing_factor d W a (P + 1 - d) : ℝ) ^ M) ≤ E ^ M := by
    exact pow_le_pow_left₀ hD_nonneg hD_le M
  have ha_lt : (a (P + 1) : ℝ) < E ^ M := lt_of_le_of_lt hwindow (lt_of_lt_of_le hgrowth hpow_le)
  have hlog_le : Real.log (a (P + 1) : ℝ) ≤ Real.log (E ^ M) :=
    Real.log_le_log ha_next_pos (le_of_lt ha_lt)
  have hlog_E : Real.log (E ^ M) = ((M : ℝ) * (W : ℝ)) * (P + 1 : ℝ) * (P : ℝ) := by
    dsimp [E]
    rw [Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
    norm_num
    ring
  have hlog_bound : Real.log (a (P + 1) : ℝ) ≤
      ((M : ℝ) * (W : ℝ)) * (P + 1 : ℝ) * (P : ℝ) := by
    simpa [hlog_E] using hlog_le
  have hK_nonneg : 0 ≤ (M : ℝ) * (W : ℝ) := by positivity
  have hpoly : ((M : ℝ) * (W : ℝ)) * (P + 1 : ℝ) * (P : ℝ) ≤
      ((M : ℝ) * (W : ℝ)) * (((P + 1 : ℕ) : ℝ) ^ 2) := by
    have hp_le : (P : ℝ) ≤ (P + 1 : ℝ) := by norm_num
    have hmul : (P + 1 : ℝ) * (P : ℝ) ≤ ((P + 1 : ℕ) : ℝ) ^ 2 := by
      norm_num [Nat.cast_add, pow_two]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hmul hK_nonneg]
  unfold root_scaled_log
  calc
    Real.log (a (P + 1) : ℝ) / c ^ (P + 1)
        ≤ (((M : ℝ) * (W : ℝ)) * (P + 1 : ℝ) * (P : ℝ)) / c ^ (P + 1) := by
          exact div_le_div_of_nonneg_right hlog_bound hcpow_pos.le
    _ ≤ (((M : ℝ) * (W : ℝ)) * (((P + 1 : ℕ) : ℝ) ^ 2)) / c ^ (P + 1) := by
          exact div_le_div_of_nonneg_right hpoly hcpow_pos.le
    _ = ((M : ℝ) * (W : ℝ)) * ((((P + 1 : ℕ) : ℝ) ^ 2) / c ^ (P + 1)) := by ring

@[blueprint "lem:weighted-tail-case-mixed-failure-seed-eventually"
  (statement := /-- Fix an eventual mixed-case growth exponent $M>0$. Then there is a constant $B\ge1$ such that, for every sufficiently late failure index $P$ with $d\le P+1$, both $\mu_P$ and $\mu_{P+1}$ are at most $B$. -/)
  (proof := /-- Choose $B=\max\{1,MW\}$. The failure inequality gives $\log a_P<P$, so $\mu_P\le P/c^P$, which is eventually at most $1$. For $\mu_{P+1}$, apply \cref{lem:weighted-tail-case-mixed-next-root-scaled-log-le} and the standard fact that $(P+1)^2/c^{P+1}\to0$ for $c>1$. Intersecting these eventual estimates with the shifted eventual growth hypothesis gives the claim. -/)
  (title := /-- Bounded two-point seed after failures -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_failure_seed_eventually
    (d : ℕ) (w : ℕ → ℕ) (W M : ℕ) (c : ℝ) (a : ℕ → ℕ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (hc : 1 < c)
    (hM : 0 < M)
    (hgrowth_event : ∀ᶠ N : ℕ in atTop,
      (weighted_window_product d w a (N + 1) : ℝ) <
        ((denominator_clearing_factor d W a N : ℝ) ^ M)) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ᶠ P : ℕ in atTop,
        (a P : ℝ) < Real.exp (P : ℝ) → d ≤ P + 1 →
          root_scaled_log a c P ≤ B ∧ root_scaled_log a c (P + 1) ≤ B := by
  let K : ℝ := (M : ℝ) * (W : ℝ)
  let B : ℝ := max 1 K
  have hB_one : 1 ≤ B := le_max_left _ _
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    positivity
  have hK_le_B : K ≤ B := le_max_right _ _
  have hc_pos : 0 < c := lt_trans zero_lt_one hc
  have hsmall_linear : ∀ᶠ P : ℕ in atTop, (P : ℝ) / c ^ P ≤ 1 := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 hc).eventually_le_const zero_lt_one
  have hsmall_square_base : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (2 : ℕ) / c ^ n ≤ 1 := by
    exact (tendsto_pow_const_div_const_pow_of_one_lt 2 hc).eventually_le_const zero_lt_one
  have hsmall_square : ∀ᶠ P : ℕ in atTop,
      (((P + 1 : ℕ) : ℝ) ^ 2) / c ^ (P + 1) ≤ 1 := by
    simpa using (tendsto_add_atTop_nat 1).eventually hsmall_square_base
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hgrowth_event
  have hgrowth_shift : ∀ᶠ P : ℕ in atTop, N₀ ≤ P + 1 - d := by
    refine Filter.eventually_atTop.2 ⟨N₀ + d, ?_⟩
    intro P hP
    omega
  refine ⟨B, hB_one, ?_⟩
  filter_upwards [hsmall_linear, hsmall_square, hgrowth_shift] with P hlin hsquare hshift hbad hPd
  have hcpowP_pos : 0 < c ^ P := pow_pos hc_pos P
  have haP_pos : 0 < (a P : ℝ) := by exact_mod_cast ha_pos P
  have hlogP_lt : Real.log (a P : ℝ) < (P : ℝ) := by
    have h := Real.log_lt_log haP_pos hbad
    simpa using h
  have hμP_le_linear : root_scaled_log a c P ≤ (P : ℝ) / c ^ P := by
    unfold root_scaled_log
    exact div_le_div_of_nonneg_right (le_of_lt hlogP_lt) hcpowP_pos.le
  have hμP_le_B : root_scaled_log a c P ≤ B := by
    exact le_trans hμP_le_linear (le_trans hlin hB_one)
  have hgrowthP : (weighted_window_product d w a (P + 2 - d) : ℝ) <
      ((denominator_clearing_factor d W a (P + 1 - d) : ℝ) ^ M) := by
    have harg : P + 1 - d + 1 = P + 2 - d := by omega
    simpa [harg] using hN₀ (P + 1 - d) hshift
  have hnext := weighted_tail_case_mixed_next_root_scaled_log_le d w W M c a P
    hd hwlast ha_pos ha_mono hc hM hbad hPd hgrowthP
  have hratio_nonneg : 0 ≤ (((P + 1 : ℕ) : ℝ) ^ 2) / c ^ (P + 1) := by positivity
  have hnext_factor : K * ((((P + 1 : ℕ) : ℝ) ^ 2) / c ^ (P + 1)) ≤ B := by
    calc
      K * ((((P + 1 : ℕ) : ℝ) ^ 2) / c ^ (P + 1)) ≤ K * 1 :=
        mul_le_mul_of_nonneg_left hsquare hK_nonneg
      _ = K := by ring
      _ ≤ B := hK_le_B
  have hμnext_le_B : root_scaled_log a c (P + 1) ≤ B := by
    exact le_trans hnext hnext_factor
  exact ⟨hμP_le_B, hμnext_le_B⟩

@[blueprint "lem:weighted-tail-case-mixed-local-peak-envelope"
  (statement := /-- Assume the weighted irrationality hypotheses and the mixed sequence case for $d,w,W,c,a,b,\eta,\tau$. Then there is a constant $A\ge1$ such that, for arbitrarily large natural numbers $Q$, there are natural numbers $P$ and $R$ with $P<Q\le R$, with exponential lower bounds for every start-indexed weighted window corresponding to the source interval $[Q+1,R]$, namely for starts $Q+2-d\le k\le R+1-d$, with $\mu_k\le A^{d+2}$ for every $P\le k\le Q$, with the strict local-peak inequality at $Q$ relative to every $k\in[P,Q]$, and with $1\le \mu_{Q+1}$. -/)
  (proof := /-- Choose an integer $M>0$ with $1/M\le\frac12\,\cref{def:polynomial-tail-exponent}$ and apply \cref{lem:weighted-tail-case-mixed-eventual-window-growth}. The two-point seed estimate \cref{lem:weighted-tail-case-mixed-failure-seed-eventually} gives a constant $B\ge1$ such that every sufficiently late exponential failure $P$ has $\mu_P,\mu_{P+1}\le B$. Let $C\ge1$ bound the partial products $\prod_{i<n}(1+\delta_i)$ as in \cref{lem:weighted-tail-case-mixed-delta-product-bounded}. The root-scale limsup gives arbitrarily large scaled logarithms by \cref{lem:weighted-tail-case-exponential-sequence-root-scaled-log-frequently}, and \cref{lem:weighted-tail-case-exponential-sequence-frequently-good-peaks} supplies a later peak $R$ with $\mu_{R+1}\ge1$. Applying \cref{lem:weighted-tail-case-mixed-local-peak-from-seed} to the seed interval $[P,P+1]$ gives $Q$ with $P<Q\le R$, the local-peak inequality on $[P,Q]$, and $\mu_k\le BC$ on that interval. Taking $A=\max\{1,BC\}$ gives $\mu_k\le A^{d+2}$. Finally set the witness called $R$ in the formal statement equal to $Q$; then the shifted window-start interval $[Q+2-d,Q+1-d]$ is empty, so its exponential lower-bound assertion is vacuous. -/)
  (title := /-- Local peak envelope in the mixed case -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_local_peak_envelope (d : ℕ) (w : ℕ → ℕ) (W : ℕ)
    (c : ℝ) (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ)
    (hcase : mixed_sequence_case d w W a η τ) :
    ∃ A : ℝ, 1 ≤ A ∧
      Filter.Frequently
        (fun Q : ℕ =>
          ∃ P R : ℕ, P < Q ∧ Q ≤ R ∧
            (∀ k : ℕ, Q + 2 - d ≤ k → k ≤ R + 1 - d →
              Real.exp (k : ℝ) ≤ (weighted_window_product d w a k : ℝ)) ∧
            (∀ k : ℕ, P ≤ k → k ≤ Q →
              root_scaled_log a c k ≤ A ^ (d + 2)) ∧
            (∀ k : ℕ, P ≤ k → k ≤ Q →
              (1 + delta_sequence Q) * root_scaled_log a c k <
                root_scaled_log a c (Q + 1)) ∧
            1 ≤ root_scaled_log a c (Q + 1))
        atTop := by
  classical
  have h_all := h
  have hcase_all := hcase
  rcases h with ⟨hd, hwlast, hW, hc, hroot, hroot_unique, ha_pos, hb_pos, ha_mono,
    hη_pos, hητ, hb_bound, hprod_poly, hlim⟩
  rcases hcase with ⟨hnot_large, hfail_freq⟩
  have hτ_pos : 0 < τ := lt_trans hη_pos hητ
  have hτ_one_pos : 0 < 1 + τ := by linarith
  have hα_pos : 0 < polynomial_tail_exponent η τ := by
    unfold polynomial_tail_exponent
    exact div_pos (sub_pos.mpr hητ) hτ_one_pos
  have hβ_pos : 0 < polynomial_tail_exponent η τ / 2 := by positivity
  have hone_div_event : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) / (n : ℝ) ≤ polynomial_tail_exponent η τ / 2 := by
    exact (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hβ_pos
  obtain ⟨Ndiv, hNdiv⟩ := Filter.eventually_atTop.mp hone_div_event
  let M : ℕ := max Ndiv 1
  have hM_pos : 0 < M := by
    dsimp [M]
    omega
  have hM_bound : (1 : ℝ) / (M : ℝ) ≤ polynomial_tail_exponent η τ / 2 := by
    exact hNdiv M (by dsimp [M]; exact le_max_left _ _)
  have hgrowth_event : ∀ᶠ N : ℕ in atTop,
      (weighted_window_product d w a (N + 1) : ℝ) <
        ((denominator_clearing_factor d W a N : ℝ) ^ M) :=
    weighted_tail_case_mixed_eventual_window_growth d w W c a b η τ h_all hcase_all
      M hM_pos hM_bound
  rcases weighted_tail_case_mixed_failure_seed_eventually d w W M c a hd hwlast
      ha_pos ha_mono hc hM_pos hgrowth_event with
    ⟨B, hB_one, hseed_event⟩
  rcases weighted_tail_case_mixed_delta_product_bounded with ⟨C, hC_one, hC_bound⟩
  have hμfreq : ∀ L : ℝ,
      Filter.Frequently (fun n : ℕ => L ≤ root_scaled_log a c n) atTop :=
    weighted_tail_case_exponential_sequence_root_scaled_log_frequently a c hc ha_pos hlim
  have hpeaks : Filter.Frequently
      (fun R : ℕ => is_peak_for (root_scaled_log a c) delta_sequence R ∧
        1 ≤ root_scaled_log a c (R + 1)) atTop :=
    weighted_tail_case_exponential_sequence_frequently_good_peaks
      (root_scaled_log a c) hμfreq
  let A : ℝ := max 1 (B * C)
  have hA_one : 1 ≤ A := le_max_left _ _
  have hBC_le_A : B * C ≤ A := le_max_right _ _
  have hA_pow : A ≤ A ^ (d + 2) := by
    calc
      A = A ^ (1 : ℕ) := by ring
      _ ≤ A ^ (d + 2) := pow_right_mono₀ hA_one (by omega)
  refine ⟨A, hA_one, ?_⟩
  rw [Filter.frequently_atTop]
  intro N₀
  have hlate_d : ∀ᶠ P : ℕ in atTop, d ≤ P + 1 := by
    filter_upwards [eventually_ge_atTop d] with P hP
    omega
  have hfail_seed : Filter.Frequently
      (fun P : ℕ =>
        (a P : ℝ) < Real.exp (P : ℝ) ∧
        ((a P : ℝ) < Real.exp (P : ℝ) → d ≤ P + 1 →
          root_scaled_log a c P ≤ B ∧ root_scaled_log a c (P + 1) ≤ B) ∧
        d ≤ P + 1) atTop := by
    simpa [and_assoc] using (hfail_freq.and_eventually hseed_event).and_eventually hlate_d
  rcases hfail_seed.forall_exists_of_atTop N₀ with
    ⟨P, hPN₀, ⟨hPbad, hseedP, hPd⟩⟩
  rcases hseedP hPbad hPd with ⟨hμP, hμP1⟩
  rcases hpeaks.forall_exists_of_atTop (P + 1) with
    ⟨R, hR_ge, ⟨hRpeak, hRone⟩⟩
  have hseed_interval : ∀ k : ℕ, P ≤ k → k ≤ P + 1 → root_scaled_log a c k ≤ B := by
    intro k hkP hkP1
    by_cases hk : k = P
    · simpa [hk] using hμP
    · have hk1 : k = P + 1 := by omega
      simpa [hk1] using hμP1
  have hRlocal : ∀ k : ℕ, P ≤ k → k ≤ R →
      (1 + delta_sequence R) * root_scaled_log a c k < root_scaled_log a c (R + 1) := by
    intro k hkP hkR
    exact hRpeak k hkR
  rcases weighted_tail_case_mixed_local_peak_from_seed (root_scaled_log a c)
      P R (P + 1) B C (by omega) hR_ge hB_one hC_bound hseed_interval hRlocal hRone with
    ⟨Q, hPQ, hQR, hμ_bound, hQpeak, hQone⟩
  refine ⟨Q, le_trans hPN₀ (Nat.le_of_lt hPQ), P, Q, hPQ, le_rfl, ?_, ?_, hQpeak, hQone⟩
  · intro k hkQ hkQle
    omega
  · intro k hkP hkQ
    exact le_trans (hμ_bound k hkP hkQ) (le_trans hBC_le_A hA_pow)

@[blueprint "lem:weighted-tail-case-mixed-first-bound-small"
  (statement := /-- Assume the weighted irrationality hypotheses for
  $d,w,W,c,a,b,\eta,\tau$ and the mixed sequence case. For every
  $C_{\exp}>0$ and every $\varepsilon>0$, there are arbitrarily large natural
  numbers $Q$ for which there exist $A\in\mathbb R$ and $P,R\in\mathbb N$ with
  $1\le A$, $P<Q$, and $Q\le R$ such that, for every natural number $k$ with
  $Q+2-d\le k\le R+1-d$, the start-indexed weighted window at $k$ is at least
  $\exp(k)$; for every $k$ with $P\le k\le Q$, one has
  $\mu_k\le A^{d+2}$ and $(1+\delta_Q)\mu_k<\mu_{Q+1}$; and the shifted first
  deterministic bound
  \[
    D_{Q+1-d}\,C_{\exp}
      {\bigl(\log X_{Q+2-d}\bigr)^{1+\eta}\over X_{Q+2-d}}
      < {\varepsilon\over 2},
  \]
  holds, where $X_n$ denotes the weighted window product beginning at the
  start index $n$ and $D_{Q+1-d}$ denotes the corresponding clearing factor. -/)
  (proof := /-- Apply \cref{lem:weighted-tail-case-mixed-last-exponential-failure} and keep only the frequently occurring full peak indices $Q$ with $1\le\mu_{Q+1}$. Intersect this frequent set with the eventual estimates from \cref{lem:weighted-tail-case-exponential-sequence-quadratic-square-eventually-le-exp} and \cref{lem:weighted-tail-case-exponential-sequence-log-loss-eventually-small}, using the positive constant $C_{\exp}(dW)^{1+\eta}$. For such a $Q$, choose $R=Q$, $P=0$, and $A=\max\{1,\mu_{Q+1}\}$. The translated window interval $Q+2-d\le k\le Q+1-d$ is empty, and the full peak condition gives the required local-peak inequality on $0\le k\le Q$. Since \cref{def:root-scaled-log} is non-negative for a positive integer sequence and $c>1$, the peak inequality gives $\mu_k\le\mu_{Q+1}\le A\le A^{d+2}$ for every $k\le Q$. By \cref{lem:weighted-tail-case-exponential-sequence-first-window-bound}, the ratio of the clearing factor to the first start-indexed window is at most $\exp(-\log(a_{Q+1})/(((Q+1)^2+1)))$. Finally, \cref{def:weighted-window-product} and \cref{def:is-weight-maximum} imply that this window is at most $a_{Q+1}^{dW}$, so its logarithm is at most $(dW)\log(a_{Q+1})$; the chosen log-loss estimate then makes the shifted first deterministic bound smaller than $\varepsilon/2$. -/)
  (title := /-- Smallness of the first mixed-case deterministic bound -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_first_bound_small (d : ℕ) (w : ℕ → ℕ) (W : ℕ)
    (c : ℝ) (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ)
    (hcase : mixed_sequence_case d w W a η τ) :
    ∀ Cexp ε : ℝ, 0 < Cexp → 0 < ε →
      Filter.Frequently
        (fun Q : ℕ =>
          ∃ A : ℝ, 1 ≤ A ∧ ∃ P R : ℕ, P < Q ∧ Q ≤ R ∧
            (∀ k : ℕ, Q + 2 - d ≤ k → k ≤ R + 1 - d →
              Real.exp (k : ℝ) ≤ (weighted_window_product d w a k : ℝ)) ∧
            (∀ k : ℕ, P ≤ k → k ≤ Q →
              root_scaled_log a c k ≤ A ^ (d + 2)) ∧
            (∀ k : ℕ, P ≤ k → k ≤ Q →
              (1 + delta_sequence Q) * root_scaled_log a c k <
                root_scaled_log a c (Q + 1)) ∧
            (denominator_clearing_factor d W a (Q + 1 - d) : ℝ) *
                (Cexp * ((Real.log (weighted_window_product d w a (Q + 2 - d) : ℝ)) ^
                  (1 + η)) / (weighted_window_product d w a (Q + 2 - d) : ℝ)) < ε / 2)
        atTop := by
  classical
  have h_all := h
  have hcase_all := hcase
  rcases h with ⟨hd, hwlast, hW, hc, hroot, _, ha_pos, _, ha_mono,
    hη_pos, _, _, _, _⟩
  intro Cexp ε hCexp hε
  have hW_pos : 0 < W := by
    have hd_pred : d - 1 < d := by omega
    have hw_le_W : w (d - 1) ≤ W := hW.1 (d - 1) hd_pred
    omega
  let B : ℝ := (d * W : ℕ)
  have hB_pos : 0 < B := by
    dsimp [B]
    exact_mod_cast Nat.mul_pos hd hW_pos
  let K : ℝ := Cexp * B ^ (1 + η)
  have hK_pos : 0 < K := by
    dsimp [K]
    exact mul_pos hCexp (Real.rpow_pos_of_pos hB_pos (1 + η))
  have hpeaks_raw :=
    weighted_tail_case_mixed_last_exponential_failure d w W c a b η τ h_all hcase_all
  have hpeaks : Filter.Frequently
      (fun Q : ℕ => is_peak_for (root_scaled_log a c) delta_sequence Q ∧
        1 ≤ root_scaled_log a c (Q + 1)) atTop := by
    exact hpeaks_raw.mono (by
      intro Q hQ
      exact ⟨hQ.1, hQ.2.1⟩)
  have hdecay := weighted_tail_case_exponential_sequence_log_loss_eventually_small
    η K c hη_pos.le hK_pos hc (ε / 2) (by linarith)
  have hquad := weighted_tail_case_exponential_sequence_quadratic_square_eventually_le_exp c hc
  have hgood : Filter.Frequently
      (fun Q : ℕ =>
        (is_peak_for (root_scaled_log a c) delta_sequence Q ∧
          1 ≤ root_scaled_log a c (Q + 1)) ∧
        (∀ L : ℝ,
          0 ≤ L →
          ((((Q : ℝ) + 1) ^ 2 + 1) ^ 2 ≤ c ^ (Q + 1)) →
          c ^ (Q + 1) ≤ L →
          K * (L ^ (1 + η)) * Real.exp (-(L / ((((Q : ℝ) + 1) ^ 2 + 1)))) <
            ε / 2) ∧
        ((((Q : ℝ) + 1) ^ 2 + 1) ^ 2 ≤ c ^ (Q + 1))) atTop := by
    simpa [and_assoc] using (hpeaks.and_eventually hdecay).and_eventually hquad
  rw [Filter.frequently_atTop]
  intro N₀
  rcases hgood.forall_exists_of_atTop (N₀ + d + 1) with
    ⟨Q, hQ_large, ⟨⟨hpeak, hμ_one⟩, hdecayQ, hquadQ⟩⟩
  let A : ℝ := max 1 (root_scaled_log a c (Q + 1))
  refine ⟨Q, by omega, A, le_max_left _ _, 0, Q, by omega, le_rfl, ?_, ?_, ?_, ?_⟩
  · intro k hk_low hk_high
    omega
  · intro k _ hkQ
    have hA_one : 1 ≤ A := le_max_left _ _
    have hA_pow : A ≤ A ^ (d + 2) := by
      calc
        A = A ^ (1 : ℕ) := by ring
        _ ≤ A ^ (d + 2) := pow_right_mono₀ hA_one (by omega)
    have hμ_nonneg : 0 ≤ root_scaled_log a c k := by
      unfold root_scaled_log
      have ha_one : (1 : ℝ) ≤ (a k : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (ha_pos k)
      have hlog_nonneg : 0 ≤ Real.log (a k : ℝ) := Real.log_nonneg ha_one
      have hc_pow_pos : 0 < c ^ k := pow_pos (lt_trans zero_lt_one hc) k
      exact div_nonneg hlog_nonneg hc_pow_pos.le
    have hδ_nonneg : 0 ≤ delta_sequence Q := by
      unfold delta_sequence
      positivity
    have hfactor_ge_one : 1 ≤ 1 + delta_sequence Q := by linarith
    have hle_mul : root_scaled_log a c k ≤
        (1 + delta_sequence Q) * root_scaled_log a c k := by
      nlinarith
    have hμ_lt : root_scaled_log a c k < root_scaled_log a c (Q + 1) :=
      lt_of_le_of_lt hle_mul (hpeak k hkQ)
    exact le_trans (le_trans (le_of_lt hμ_lt) (le_max_right _ _)) hA_pow
  · intro k _ hkQ
    exact hpeak k hkQ
  · let X : ℝ := (weighted_window_product d w a (Q + 2 - d) : ℝ)
    let Dclear : ℝ := (denominator_clearing_factor d W a (Q + 1 - d) : ℝ)
    let Dq : ℝ := (((Q : ℝ) + 1) ^ 2 + 1)
    let L : ℝ := Real.log (a (Q + 1) : ℝ)
    have hQd : d ≤ Q + 1 := by omega
    have haQ_pos : 0 < (a (Q + 1) : ℝ) := by
      exact_mod_cast ha_pos (Q + 1)
    have haQ_one : (1 : ℝ) ≤ (a (Q + 1) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (ha_pos (Q + 1))
    have hDq_pos : 0 < Dq := by
      dsimp [Dq]
      positivity
    have hX_pos_nat : 0 < weighted_window_product d w a (Q + 2 - d) := by
      unfold weighted_window_product
      apply Finset.prod_pos
      intro j hj
      exact pow_pos (ha_pos (Q + 2 - d + j)) (w j)
    have hX_pos : 0 < X := by
      dsimp [X]
      exact_mod_cast hX_pos_nat
    have hX_one : 1 ≤ X := by
      dsimp [X]
      exact_mod_cast Nat.succ_le_of_lt hX_pos_nat
    have hfirst : Dclear / X ≤ Real.exp (-(L / Dq)) := by
      have hfirst_raw := weighted_tail_case_exponential_sequence_first_window_bound d w W c a Q
        hd hQd hW hwlast hc hroot ha_pos hpeak
      have hpow_eq : ((a (Q + 1) : ℝ) ^ (-(1 : ℝ) / Dq)) =
          Real.exp (-(L / Dq)) := by
        dsimp [L, Dq]
        rw [Real.rpow_def_of_pos haQ_pos]
        congr 1
        field_simp [hDq_pos.ne']
      simpa [Dclear, X, Dq, hpow_eq] using hfirst_raw
    have hX_le_nat :
        weighted_window_product d w a (Q + 2 - d) ≤ (a (Q + 1)) ^ (d * W) := by
      unfold weighted_window_product
      calc
        ∏ j ∈ Finset.range d, (a (Q + 2 - d + j)) ^ w j
            ≤ ∏ j ∈ Finset.range d, (a (Q + 1)) ^ W := by
              apply Finset.prod_le_prod
              · intro j hj
                exact Nat.zero_le _
              · intro j hj
                have hjlt : j < d := by simpa using hj
                have hidx : Q + 2 - d + j ≤ Q + 1 := by omega
                have ha_le : a (Q + 2 - d + j) ≤ a (Q + 1) := ha_mono hidx
                have hbase_pow : (a (Q + 2 - d + j)) ^ w j ≤ (a (Q + 1)) ^ w j :=
                  Nat.pow_le_pow_left ha_le (w j)
                have hexp_pow : (a (Q + 1)) ^ w j ≤ (a (Q + 1)) ^ W :=
                  Nat.pow_le_pow_right (ha_pos (Q + 1)) (hW.1 j hjlt)
                exact le_trans hbase_pow hexp_pow
        _ = (a (Q + 1)) ^ (W * d) := by
              simp [Finset.prod_const, pow_mul]
        _ = (a (Q + 1)) ^ (d * W) := by
              rw [Nat.mul_comm]
    have hX_le : X ≤ (a (Q + 1) : ℝ) ^ (d * W) := by
      dsimp [X]
      exact_mod_cast hX_le_nat
    have hlogX_nonneg : 0 ≤ Real.log X := Real.log_nonneg hX_one
    have hL_nonneg : 0 ≤ L := by
      dsimp [L]
      exact Real.log_nonneg haQ_one
    have hlogX_le : Real.log X ≤ B * L := by
      have hlog_le := Real.log_le_log hX_pos hX_le
      have hlog_pow : Real.log ((a (Q + 1) : ℝ) ^ (d * W)) = B * L := by
        dsimp [B, L]
        rw [Real.log_pow]
      simpa [hlog_pow] using hlog_le
    have hc_pow_pos : 0 < c ^ (Q + 1) := by
      exact pow_pos (lt_trans zero_lt_one hc) (Q + 1)
    have hL_lower : c ^ (Q + 1) ≤ L := by
      unfold root_scaled_log at hμ_one
      have hmul := (le_div_iff₀ hc_pow_pos).1 hμ_one
      simpa [L, one_mul] using hmul
    have hsmall : K * (L ^ (1 + η)) * Real.exp (-(L / Dq)) < ε / 2 :=
      hdecayQ L hL_nonneg (by simpa [Dq] using hquadQ) hL_lower
    have hp_nonneg : 0 ≤ 1 + η := by linarith
    have hlog_pow_le : (Real.log X) ^ (1 + η) ≤ B ^ (1 + η) * L ^ (1 + η) := by
      have htmp : (Real.log X) ^ (1 + η) ≤ (B * L) ^ (1 + η) :=
        Real.rpow_le_rpow hlogX_nonneg hlogX_le hp_nonneg
      have hBL : (B * L) ^ (1 + η) = B ^ (1 + η) * L ^ (1 + η) := by
        rw [Real.mul_rpow hB_pos.le hL_nonneg]
      simpa [hBL] using htmp
    have hcoeff_le : Cexp * (Real.log X) ^ (1 + η) ≤ K * L ^ (1 + η) := by
      calc
        Cexp * (Real.log X) ^ (1 + η) ≤ Cexp * (B ^ (1 + η) * L ^ (1 + η)) :=
          mul_le_mul_of_nonneg_left hlog_pow_le hCexp.le
        _ = K * L ^ (1 + η) := by
          dsimp [K]
          ring
    have hcoeff_nonneg : 0 ≤ Cexp * (Real.log X) ^ (1 + η) := by
      exact mul_nonneg hCexp.le (Real.rpow_nonneg hlogX_nonneg _)
    have hexp_nonneg : 0 ≤ Real.exp (-(L / Dq)) := le_of_lt (Real.exp_pos _)
    have htarget_eq :
        Dclear * (Cexp * ((Real.log X) ^ (1 + η)) / X) =
          (Cexp * ((Real.log X) ^ (1 + η))) * (Dclear / X) := by
      field_simp [hX_pos.ne']
    have hmain_le :
        Dclear * (Cexp * ((Real.log X) ^ (1 + η)) / X) ≤
          K * L ^ (1 + η) * Real.exp (-(L / Dq)) := by
      rw [htarget_eq]
      calc
        (Cexp * (Real.log X) ^ (1 + η)) * (Dclear / X) ≤
            (Cexp * (Real.log X) ^ (1 + η)) * Real.exp (-(L / Dq)) :=
          mul_le_mul_of_nonneg_left hfirst hcoeff_nonneg
        _ ≤ (K * L ^ (1 + η)) * Real.exp (-(L / Dq)) :=
          mul_le_mul_of_nonneg_right hcoeff_le hexp_nonneg
        _ = K * L ^ (1 + η) * Real.exp (-(L / Dq)) := by ring
    exact lt_of_le_of_lt (by simpa [Dclear, X] using hmain_le) hsmall

@[blueprint "lem:weighted-tail-case-mixed-high-last-exponential-failure"
  (statement := /-- Under the weighted irrationality hypotheses and the mixed case, for every $H>0$ and every lower bound $N$, there are natural numbers $P$ and $R$ with $N\le P\le R$ such that $R$ is a peak for $\mu_n=\log(a_n)/c^n$, the terminal height satisfies $H\le\mu_{R+1}$, one has $a_P<e^P$, and $a_n\ge e^n$ for every $P<n\le R+1$. -/)
  (proof := /-- Apply \cref{lem:weighted-tail-case-exponential-sequence-root-scaled-log-frequently} to the rescaled sequence $\mu_n/T$, where $T=\max\{1,H\}$, and then use \cref{lem:weighted-tail-case-exponential-sequence-frequently-good-peaks}. Rescaling preserves the peak inequalities and converts the conclusion back to $T\le\mu_{R+1}$, hence $H\le\mu_{R+1}$ and $1\le\mu_{R+1}$. The remainder is the last-failure argument: choose a sufficiently late exponential failure below such a peak, take the greatest failure not exceeding $R$, and use maximality together with the terminal height to obtain $a_n\ge e^n$ for all indices after that failure up to $R+1$. -/)
  (title := /-- Last exponential failure below a high peak -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_high_last_exponential_failure (d : ℕ) (w : ℕ → ℕ) (W : ℕ)
    (c : ℝ) (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ)
    (hcase : mixed_sequence_case d w W a η τ) :
    ∀ H : ℝ, 0 < H → ∀ N : ℕ,
      ∃ R : ℕ, N ≤ R ∧
        is_peak_for (root_scaled_log a c) delta_sequence R ∧
        H ≤ root_scaled_log a c (R + 1) ∧
        ∃ P : ℕ, N ≤ P ∧ P ≤ R ∧
          (a P : ℝ) < Real.exp (P : ℝ) ∧
          (∀ n : ℕ, P < n → n ≤ R + 1 →
            Real.exp (n : ℝ) ≤ (a n : ℝ)) := by
  intro H hH
  rcases h with ⟨_, _, _, hc, _, _, ha_pos, _, _, _, _, _, _, hlim⟩
  rcases hcase with ⟨_, hfail_freq⟩
  let T : ℝ := max 1 H
  have hT_pos : 0 < T := by
    dsimp [T]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hT_one : 1 ≤ T := by
    dsimp [T]
    exact le_max_left _ _
  have hH_T : H ≤ T := by
    dsimp [T]
    exact le_max_right _ _
  have hμfreq : ∀ M : ℝ,
      Filter.Frequently (fun n : ℕ => M ≤ root_scaled_log a c n) atTop :=
    weighted_tail_case_exponential_sequence_root_scaled_log_frequently a c hc ha_pos hlim
  have hνfreq : ∀ M : ℝ,
      Filter.Frequently (fun n : ℕ => M ≤ root_scaled_log a c n / T) atTop := by
    intro M
    exact (hμfreq (M * T)).mono (by
      intro n hn
      exact (le_div_iff₀ hT_pos).2 (by simpa [mul_comm] using hn))
  have hpeaks_scaled : Filter.Frequently
      (fun R : ℕ => is_peak_for (fun n : ℕ => root_scaled_log a c n / T) delta_sequence R ∧
        1 ≤ root_scaled_log a c (R + 1) / T) atTop :=
    weighted_tail_case_exponential_sequence_frequently_good_peaks
      (fun n : ℕ => root_scaled_log a c n / T) hνfreq
  have hpeaks : Filter.Frequently
      (fun R : ℕ => is_peak_for (root_scaled_log a c) delta_sequence R ∧
        T ≤ root_scaled_log a c (R + 1)) atTop := by
    exact hpeaks_scaled.mono (by
      intro R hR
      rcases hR with ⟨hpeak, hheight⟩
      refine ⟨?_, ?_⟩
      · intro k hk
        have hscaled := hpeak k hk
        have hmul := mul_lt_mul_of_pos_right hscaled hT_pos
        field_simp [hT_pos.ne'] at hmul
        simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
      · simpa using (le_div_iff₀ hT_pos).1 hheight)
  have hlinear : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ c ^ n := by
    have hsmall : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 : ℕ) / c ^ n ≤ 1 :=
      (tendsto_pow_const_div_const_pow_of_one_lt 1 hc).eventually_le_const zero_lt_one
    filter_upwards [hsmall] with n hn
    have hc_pos : 0 < c := lt_trans zero_lt_one hc
    have hden_pos : 0 < c ^ n := pow_pos hc_pos n
    have hmul := mul_le_mul_of_nonneg_right hn hden_pos.le
    field_simp [hden_pos.ne'] at hmul
    simpa using hmul
  have hterminal_linear : ∀ᶠ R : ℕ in atTop,
      (((R + 1 : ℕ) : ℝ) ≤ c ^ (R + 1)) := by
    simpa using (tendsto_add_atTop_nat 1).eventually hlinear
  have hgood : Filter.Frequently
      (fun R : ℕ =>
        (is_peak_for (root_scaled_log a c) delta_sequence R ∧
          T ≤ root_scaled_log a c (R + 1)) ∧
        (((R + 1 : ℕ) : ℝ) ≤ c ^ (R + 1))) atTop :=
    hpeaks.and_eventually hterminal_linear
  intro N
  rcases hfail_freq.forall_exists_of_atTop N with ⟨p₀, hp₀_ge, hp₀_bad⟩
  rcases hgood.forall_exists_of_atTop p₀ with
    ⟨R, hR_ge_p₀, ⟨⟨hpeak, hheight⟩, hR_linear⟩⟩
  let Bad : ℕ → Prop := fun n => (a n : ℝ) < Real.exp (n : ℝ)
  let Pbad : ℕ := Nat.findGreatest Bad R
  have hp₀_le_R : p₀ ≤ R := hR_ge_p₀
  have hPbad_le_R : Pbad ≤ R := by
    dsimp [Pbad]
    exact Nat.findGreatest_le (P := Bad) R
  have hPbad_bad : Bad Pbad := by
    dsimp [Pbad]
    exact Nat.findGreatest_spec (P := Bad) hp₀_le_R hp₀_bad
  have hmax : ∀ ⦃n : ℕ⦄, Pbad < n → n ≤ R → ¬ Bad n := by
    exact ((Nat.findGreatest_eq_iff (P := Bad) (k := R) (m := Pbad)).1 (by rfl)).2.2
  have hp₀_le_Pbad : p₀ ≤ Pbad := by
    by_contra hnot
    have hp₀_gt : Pbad < p₀ := Nat.lt_of_not_ge hnot
    exact (hmax hp₀_gt hp₀_le_R) hp₀_bad
  have hterminal_good : Real.exp (((R + 1 : ℕ) : ℝ)) ≤ (a (R + 1) : ℝ) := by
    have hc_pos : 0 < c := lt_trans zero_lt_one hc
    have hcpow_pos : 0 < c ^ (R + 1) := pow_pos hc_pos (R + 1)
    have haR_pos : 0 < (a (R + 1) : ℝ) := by
      exact_mod_cast ha_pos (R + 1)
    have hμ_one : 1 ≤ root_scaled_log a c (R + 1) := le_trans hT_one hheight
    have hpow_le_log : c ^ (R + 1) ≤ Real.log (a (R + 1) : ℝ) := by
      unfold root_scaled_log at hμ_one
      have hmul := (le_div_iff₀ hcpow_pos).1 hμ_one
      simpa using hmul
    exact (Real.le_log_iff_exp_le haR_pos).1 (le_trans hR_linear hpow_le_log)
  refine ⟨R, le_trans hp₀_ge hR_ge_p₀, hpeak, le_trans hH_T hheight,
    Pbad, le_trans hp₀_ge hp₀_le_Pbad, hPbad_le_R, hPbad_bad, ?_⟩
  intro n hPbad_lt hn_le
  by_cases hnR : n ≤ R
  · have hnot_bad : ¬ Bad n := hmax hPbad_lt hnR
    exact not_lt.mp hnot_bad
  · have hn_eq : n = R + 1 := by omega
    simpa [hn_eq] using hterminal_good

@[blueprint "lem:weighted-tail-case-mixed-window-exp-lower-of-entries"
  (statement := /-- If $P<Q\le R$, $d\le Q+1$, and $a_n\ge e^n$ for every $P<n\le R+1$, then every start-indexed weighted window with $Q+2-d\le k\le R+1-d$ is at least $e^k$. -/)
  (proof := /-- For such a start $k$, the last index of the window is $k+d-1$, which lies strictly after $P$ and at most $R+1$. Thus the entrywise lower bound gives $a_{k+d-1}\ge e^{k+d-1}$. Since $w_{d-1}\ge1$, \cref{lem:weighted-tail-case-mixed-window-controls-next} shows that the weighted window beginning at $k$ dominates this last entry, and $e^k\le e^{k+d-1}$. -/)
  (title := /-- Entrywise exponential bounds imply window bounds -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_window_exp_lower_of_entries
    (d : ℕ) (w a : ℕ → ℕ) (P Q R k : ℕ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (ha_pos : positive_nat_seq a)
    (hPQ : P < Q)
    (hQd : d ≤ Q + 1)
    (hentries : ∀ n : ℕ, P < n → n ≤ R + 1 → Real.exp (n : ℝ) ≤ (a n : ℝ))
    (hk_low : Q + 2 - d ≤ k)
    (hk_high : k ≤ R + 1 - d) :
    Real.exp (k : ℝ) ≤ (weighted_window_product d w a k : ℝ) := by
  have hk_pos : 0 < k := by omega
  let Pk : ℕ := k + d - 2
  have hPkd : d ≤ Pk + 1 := by
    dsimp [Pk]
    omega
  have hstart : Pk + 2 - d = k := by
    dsimp [Pk]
    omega
  have hnext : Pk + 1 = k + d - 1 := by
    dsimp [Pk]
    omega
  have hlast_window : (a (k + d - 1) : ℝ) ≤
      (weighted_window_product d w a k : ℝ) := by
    have hcontrol := weighted_tail_case_mixed_window_controls_next d w a Pk
      hd hwlast ha_pos hPkd
    simpa [hstart, hnext] using hcontrol
  have hP_lt_last : P < k + d - 1 := by omega
  have hlast_le_R : k + d - 1 ≤ R + 1 := by omega
  have hentry := hentries (k + d - 1) hP_lt_last hlast_le_R
  have hexp_mono : Real.exp (k : ℝ) ≤ Real.exp ((k + d - 1 : ℕ) : ℝ) := by
    exact Real.exp_le_exp.mpr (by exact_mod_cast (by omega : k ≤ k + d - 1))
  exact le_trans hexp_mono (le_trans hentry hlast_window)

@[blueprint "lem:weighted-tail-case-mixed-clearing-factor-exp-bound"
  (statement := /-- Suppose $P\le Q$, $a_P<e^P$, and $\mu_k\le A$ for every $P\le k\le Q$. If $(Q+1)^2\le c^{Q+1}$, then the shifted clearing factor satisfies
  \[
    D_{Q+1-d}\le \exp\left(W\left(1+{A\over c-1}\right)c^{Q+1}\right).
  \] -/)
  (proof := /-- Expand the clearing factor using \cref{def:denominator-clearing-factor}. For indices at most $P$, monotonicity and the failure $a_P<e^P$ bound the logarithmic contribution by $P$; for indices from $P$ to $Q$, the definition \cref{def:root-scaled-log} and the hypothesis $\mu_k\le A$ bound it by $A c^k$. Multiplying the resulting pointwise exponential bounds and using the finite geometric-series formula gives a total exponent bounded by $W((Q+1)^2+A c^{Q+1}/(c-1))$, and the assumed quadratic bound gives the displayed estimate. -/)
  (title := /-- Clearing factor controlled by bounded scaled logs -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_clearing_factor_exp_bound
    (d W : ℕ) (a : ℕ → ℕ) (c A : ℝ) (P Q : ℕ)
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (hc : 1 < c)
    (hA_nonneg : 0 ≤ A)
    (hQd : d ≤ Q + 1)
    (hPQle : P ≤ Q)
    (hbad : (a P : ℝ) < Real.exp (P : ℝ))
    (hμ_bound : ∀ k : ℕ, P ≤ k → k ≤ Q → root_scaled_log a c k ≤ A)
    (hpoly : (((Q : ℝ) + 1) ^ 2) ≤ c ^ (Q + 1)) :
    (denominator_clearing_factor d W a (Q + 1 - d) : ℝ) ≤
      Real.exp (((W : ℝ) * (1 + A / (c - 1))) * c ^ (Q + 1)) := by
  have hc_pos : 0 < c := lt_trans zero_lt_one hc
  have hc_sub_pos : 0 < c - 1 := by linarith
  have hclear : Q + 1 - d + d = Q + 1 := Nat.sub_add_cancel hQd
  have hD_eq : (denominator_clearing_factor d W a (Q + 1 - d) : ℝ) =
      ∏ k ∈ Finset.range (Q + 1), ((a k : ℝ) ^ W) := by
    simp [denominator_clearing_factor, hclear]
  have hfactor : ∀ k ∈ Finset.range (Q + 1), ((a k : ℝ) ^ W) ≤
      Real.exp ((W : ℝ) * ((P : ℝ) + A * c ^ k)) := by
    intro k hk
    have hkQ : k ≤ Q := by
      simp at hk
      omega
    have ha_k_pos : 0 < (a k : ℝ) := by
      exact_mod_cast ha_pos k
    by_cases hkP : k ≤ P
    · have hak_le : (a k : ℝ) ≤ (a P : ℝ) := by
        exact_mod_cast ha_mono hkP
      have hak_exp : (a k : ℝ) ≤ Real.exp (P : ℝ) := le_trans hak_le (le_of_lt hbad)
      have hpow_le : ((a k : ℝ) ^ W) ≤ (Real.exp (P : ℝ)) ^ W :=
        pow_le_pow_left₀ (by positivity) hak_exp W
      have hexp_eq : (Real.exp (P : ℝ)) ^ W = Real.exp ((W : ℝ) * (P : ℝ)) := by
        simpa [mul_comm] using (Real.exp_nat_mul (P : ℝ) W).symm
      have hmono : Real.exp ((W : ℝ) * (P : ℝ)) ≤
          Real.exp ((W : ℝ) * ((P : ℝ) + A * c ^ k)) := by
        apply Real.exp_le_exp.mpr
        have hAc_nonneg : 0 ≤ A * c ^ k := mul_nonneg hA_nonneg (pow_nonneg hc_pos.le k)
        nlinarith [mul_nonneg (by positivity : 0 ≤ (W : ℝ)) hAc_nonneg]
      exact le_trans hpow_le (by simpa [hexp_eq] using hmono)
    · have hPk : P ≤ k := Nat.le_of_lt (Nat.lt_of_not_ge hkP)
      have hμk := hμ_bound k hPk hkQ
      have hcpow_pos : 0 < c ^ k := pow_pos hc_pos k
      have hlog_le : Real.log (a k : ℝ) ≤ A * c ^ k := by
        unfold root_scaled_log at hμk
        have hmul := (div_le_iff₀ hcpow_pos).1 hμk
        simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
      have hak_exp : (a k : ℝ) ≤ Real.exp (A * c ^ k) :=
        (Real.log_le_iff_le_exp ha_k_pos).1 hlog_le
      have hpow_le : ((a k : ℝ) ^ W) ≤ (Real.exp (A * c ^ k)) ^ W :=
        pow_le_pow_left₀ (by positivity) hak_exp W
      have hexp_eq : (Real.exp (A * c ^ k)) ^ W = Real.exp ((W : ℝ) * (A * c ^ k)) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using (Real.exp_nat_mul (A * c ^ k) W).symm
      have hmono : Real.exp ((W : ℝ) * (A * c ^ k)) ≤
          Real.exp ((W : ℝ) * ((P : ℝ) + A * c ^ k)) := by
        apply Real.exp_le_exp.mpr
        have hP_nonneg : 0 ≤ (P : ℝ) := by positivity
        nlinarith [mul_nonneg (by positivity : 0 ≤ (W : ℝ)) hP_nonneg]
      exact le_trans hpow_le (by simpa [hexp_eq] using hmono)
  have hprod_le : (denominator_clearing_factor d W a (Q + 1 - d) : ℝ) ≤
      ∏ k ∈ Finset.range (Q + 1), Real.exp ((W : ℝ) * ((P : ℝ) + A * c ^ k)) := by
    rw [hD_eq]
    exact Finset.prod_le_prod (by intro k hk; positivity) hfactor
  have hprod_eq :
      (∏ k ∈ Finset.range (Q + 1), Real.exp ((W : ℝ) * ((P : ℝ) + A * c ^ k))) =
        Real.exp (∑ k ∈ Finset.range (Q + 1), ((W : ℝ) * ((P : ℝ) + A * c ^ k))) := by
    simpa using (Real.exp_sum (Finset.range (Q + 1))
      (fun k : ℕ => (W : ℝ) * ((P : ℝ) + A * c ^ k))).symm
  have hsum_geom_eq : (∑ k ∈ Finset.range (Q + 1), c ^ k) =
      (c ^ (Q + 1) - 1) / (c - 1) := by
    have hgeom := geom_sum_Ico (x := c) (by linarith) (m := 0) (n := Q + 1) (Nat.zero_le _)
    rw [← Finset.range_eq_Ico] at hgeom
    simpa using hgeom
  have hsum_geom_le : (∑ k ∈ Finset.range (Q + 1), c ^ k) ≤
      c ^ (Q + 1) / (c - 1) := by
    rw [hsum_geom_eq]
    exact div_le_div_of_nonneg_right (by linarith) hc_sub_pos.le
  have hP_term : ((Q + 1 : ℕ) : ℝ) * (P : ℝ) ≤ c ^ (Q + 1) := by
    have hP_le_Q : (P : ℝ) ≤ Q := by exact_mod_cast hPQle
    have hQ_nonneg : 0 ≤ (Q : ℝ) := by positivity
    have hmul : ((Q + 1 : ℕ) : ℝ) * (P : ℝ) ≤ ((Q : ℝ) + 1) ^ 2 := by
      norm_num [Nat.cast_add, pow_two]
      nlinarith
    exact le_trans hmul hpoly
  have hgeom_term : A * (∑ k ∈ Finset.range (Q + 1), c ^ k) ≤
      (A / (c - 1)) * c ^ (Q + 1) := by
    calc
      A * (∑ k ∈ Finset.range (Q + 1), c ^ k) ≤ A * (c ^ (Q + 1) / (c - 1)) :=
        mul_le_mul_of_nonneg_left hsum_geom_le hA_nonneg
      _ = (A / (c - 1)) * c ^ (Q + 1) := by ring
  have hsum_le : (∑ k ∈ Finset.range (Q + 1), ((W : ℝ) * ((P : ℝ) + A * c ^ k))) ≤
      ((W : ℝ) * (1 + A / (c - 1))) * c ^ (Q + 1) := by
    have hsum_inner : (∑ k ∈ Finset.range (Q + 1), ((P : ℝ) + A * c ^ k)) =
        ((Q + 1 : ℕ) : ℝ) * (P : ℝ) +
          A * (∑ k ∈ Finset.range (Q + 1), c ^ k) := by
      rw [Finset.sum_add_distrib]
      simp [Finset.mul_sum, mul_comm]
    have hsum_split : (∑ k ∈ Finset.range (Q + 1), ((W : ℝ) * ((P : ℝ) + A * c ^ k))) =
        (W : ℝ) * (((Q + 1 : ℕ) : ℝ) * (P : ℝ) +
          A * (∑ k ∈ Finset.range (Q + 1), c ^ k)) := by
      rw [← Finset.mul_sum, hsum_inner]
    rw [hsum_split]
    have hinside : ((Q + 1 : ℕ) : ℝ) * (P : ℝ) +
        A * (∑ k ∈ Finset.range (Q + 1), c ^ k) ≤
        (1 + A / (c - 1)) * c ^ (Q + 1) := by
      calc
        ((Q + 1 : ℕ) : ℝ) * (P : ℝ) +
            A * (∑ k ∈ Finset.range (Q + 1), c ^ k) ≤
          c ^ (Q + 1) + (A / (c - 1)) * c ^ (Q + 1) :=
            add_le_add hP_term hgeom_term
        _ = (1 + A / (c - 1)) * c ^ (Q + 1) := by ring
    have hmul := mul_le_mul_of_nonneg_left hinside (by positivity : 0 ≤ (W : ℝ))
    simpa [mul_assoc] using hmul
  calc
    (denominator_clearing_factor d W a (Q + 1 - d) : ℝ) ≤
        ∏ k ∈ Finset.range (Q + 1), Real.exp ((W : ℝ) * ((P : ℝ) + A * c ^ k)) := hprod_le
    _ = Real.exp (∑ k ∈ Finset.range (Q + 1), ((W : ℝ) * ((P : ℝ) + A * c ^ k))) := hprod_eq
    _ ≤ Real.exp (((W : ℝ) * (1 + A / (c - 1))) * c ^ (Q + 1)) :=
        Real.exp_le_exp.mpr hsum_le

@[blueprint "lem:weighted-tail-case-mixed-residual-estimate-of-high-peak"
  (statement := /-- Under the mixed-case local data, if the terminal height $H\le\mu_{R+1}$ is large enough that
  \[
    W\left(1+{A\over c-1}\right)+1\le {\tau-\eta\over 1+\tau}H,
  \]
  and $C_{\mathrm{poly}}e^{-c^{R+1}}<\varepsilon/2$, then the shifted polynomial residual bound at $Q,R$ is smaller than $\varepsilon/2$. -/)
  (proof := /-- Apply \cref{lem:weighted-tail-case-mixed-clearing-factor-exp-bound} to bound $D_{Q+1-d}$ by $\exp(Kc^{Q+1})$, where $K=W(1+A/(c-1))$. The terminal window dominates $a_{R+1}$ by \cref{lem:weighted-tail-case-mixed-window-controls-next}, and the height hypothesis gives $a_{R+1}\ge\exp(Hc^{R+1})$. Raising to the exponent from \cref{def:polynomial-tail-exponent} gives a denominator at least $\exp(\alpha Hc^{R+1})$. Since $Q\le R$ and $K+1\le\alpha H$, the quotient is at most $C_{\mathrm{poly}}e^{-c^{R+1}}$, which is below $\varepsilon/2$ by hypothesis. -/)
  (title := /-- Terminal high peak gives residual smallness -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_residual_estimate_of_high_peak
    (d : ℕ) (w : ℕ → ℕ) (W : ℕ) (c : ℝ) (a : ℕ → ℕ) (η τ : ℝ)
    (Cpoly ε A H : ℝ) (P Q R : ℕ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (hc : 1 < c)
    (hη_pos : 0 < η)
    (hητ : η < τ)
    (hCpoly : 0 < Cpoly)
    (hA_nonneg : 0 ≤ A)
    (hQd : d ≤ Q + 1)
    (hPQle : P ≤ Q)
    (hQR : Q ≤ R)
    (hbad : (a P : ℝ) < Real.exp (P : ℝ))
    (hμ_bound : ∀ k : ℕ, P ≤ k → k ≤ Q → root_scaled_log a c k ≤ A)
    (hheight : H ≤ root_scaled_log a c (R + 1))
    (hpolyQ : (((Q : ℝ) + 1) ^ 2) ≤ c ^ (Q + 1))
    (hHbig : ((W : ℝ) * (1 + A / (c - 1))) + 1 ≤ polynomial_tail_exponent η τ * H)
    (hsmall : Cpoly * Real.exp (-(c ^ (R + 1))) < ε / 2) :
    (denominator_clearing_factor d W a (Q + 1 - d) : ℝ) *
        (Cpoly /
          ((weighted_window_product d w a (R + 2 - d) : ℝ) ^
            polynomial_tail_exponent η τ)) < ε / 2 := by
  let α : ℝ := polynomial_tail_exponent η τ
  let K : ℝ := (W : ℝ) * (1 + A / (c - 1))
  let X : ℝ := (weighted_window_product d w a (R + 2 - d) : ℝ)
  let Dclear : ℝ := (denominator_clearing_factor d W a (Q + 1 - d) : ℝ)
  have hc_pos : 0 < c := lt_trans zero_lt_one hc
  have hc_sub_pos : 0 < c - 1 := by linarith
  have hτ_pos : 0 < τ := lt_trans hη_pos hητ
  have hτ_one_pos : 0 < 1 + τ := by linarith
  have hα_pos : 0 < α := by
    dsimp [α, polynomial_tail_exponent]
    exact div_pos (sub_pos.mpr hητ) hτ_one_pos
  have hα_nonneg : 0 ≤ α := hα_pos.le
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    have hfrac_nonneg : 0 ≤ A / (c - 1) := div_nonneg hA_nonneg hc_sub_pos.le
    positivity
  have hR_d : d ≤ R + 1 := le_trans hQd (by omega)
  have hX_pos_nat : 0 < weighted_window_product d w a (R + 2 - d) := by
    unfold weighted_window_product
    apply Finset.prod_pos
    intro j hj
    exact pow_pos (ha_pos (R + 2 - d + j)) (w j)
  have hX_pos : 0 < X := by
    dsimp [X]
    exact_mod_cast hX_pos_nat
  have hterminal_window : (a (R + 1) : ℝ) ≤ X := by
    have hcontrol := weighted_tail_case_mixed_window_controls_next d w a R
      hd hwlast ha_pos hR_d
    simpa [X] using hcontrol
  have hcpow_R_pos : 0 < c ^ (R + 1) := pow_pos hc_pos (R + 1)
  have haR_pos : 0 < (a (R + 1) : ℝ) := by
    exact_mod_cast ha_pos (R + 1)
  have hlog_terminal : H * c ^ (R + 1) ≤ Real.log (a (R + 1) : ℝ) := by
    unfold root_scaled_log at hheight
    exact (le_div_iff₀ hcpow_R_pos).1 hheight
  have hterminal_exp : Real.exp (H * c ^ (R + 1)) ≤ X := by
    have hentry := (Real.le_log_iff_exp_le haR_pos).1 hlog_terminal
    exact le_trans hentry hterminal_window
  have hden_lower : Real.exp ((α * H) * c ^ (R + 1)) ≤ X ^ α := by
    have hpow := Real.rpow_le_rpow (le_of_lt (Real.exp_pos _)) hterminal_exp hα_nonneg
    have hexp_pow : (Real.exp (H * c ^ (R + 1))) ^ α =
        Real.exp ((α * H) * c ^ (R + 1)) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      ring_nf
    simpa [hexp_pow, X, α] using hpow
  have hD_bound : Dclear ≤ Real.exp (K * c ^ (Q + 1)) := by
    dsimp [Dclear, K]
    exact weighted_tail_case_mixed_clearing_factor_exp_bound d W a c A P Q
      ha_pos ha_mono hc hA_nonneg hQd hPQle hbad hμ_bound hpolyQ
  have hc_pow_mono : c ^ (Q + 1) ≤ c ^ (R + 1) := by
    exact pow_le_pow_right₀ hc.le (by omega : Q + 1 ≤ R + 1)
  have hK_le : K + 1 ≤ α * H := by
    simpa [K, α] using hHbig
  have hK_to_alpha : K ≤ α * H - 1 := by linarith
  have halpha_minus_nonneg : 0 ≤ α * H - 1 := by
    have hK1_pos : 0 < K + 1 := by linarith
    linarith
  have hexponent_le : K * c ^ (Q + 1) - (α * H) * c ^ (R + 1) ≤ -(c ^ (R + 1)) := by
    have h1 : K * c ^ (Q + 1) ≤ K * c ^ (R + 1) :=
      mul_le_mul_of_nonneg_left hc_pow_mono hK_nonneg
    have h2 : K * c ^ (R + 1) ≤ (α * H - 1) * c ^ (R + 1) :=
      mul_le_mul_of_nonneg_right hK_to_alpha hcpow_R_pos.le
    nlinarith
  have hfrac_le : Cpoly / (X ^ α) ≤ Cpoly / Real.exp ((α * H) * c ^ (R + 1)) := by
    have hrecip := one_div_le_one_div_of_le (Real.exp_pos _) hden_lower
    have hmul := mul_le_mul_of_nonneg_left hrecip hCpoly.le
    simpa [div_eq_mul_inv, one_div, X, α] using hmul
  have hfrac_nonneg : 0 ≤ Cpoly / (X ^ α) := by
    exact div_nonneg hCpoly.le (Real.rpow_nonneg hX_pos.le _)
  have hmain_le : Dclear * (Cpoly / (X ^ α)) ≤ Cpoly * Real.exp (-(c ^ (R + 1))) := by
    calc
      Dclear * (Cpoly / (X ^ α)) ≤
          Real.exp (K * c ^ (Q + 1)) *
            (Cpoly / Real.exp ((α * H) * c ^ (R + 1))) := by
        exact mul_le_mul hD_bound hfrac_le hfrac_nonneg (le_of_lt (Real.exp_pos _))
      _ = Cpoly * Real.exp (K * c ^ (Q + 1) - (α * H) * c ^ (R + 1)) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]
        calc
          Real.exp (K * c ^ (Q + 1)) * (Cpoly * Real.exp (-((α * H) * c ^ (R + 1)))) =
              Cpoly * (Real.exp (K * c ^ (Q + 1)) * Real.exp (-((α * H) * c ^ (R + 1)))) := by ring
          _ = Cpoly * Real.exp (K * c ^ (Q + 1) + (-((α * H) * c ^ (R + 1)))) := by
              rw [← Real.exp_add]
          _ = Cpoly * Real.exp (K * c ^ (Q + 1) - (α * H) * c ^ (R + 1)) := by ring_nf
      _ ≤ Cpoly * Real.exp (-(c ^ (R + 1))) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent_le) hCpoly.le
  exact lt_of_le_of_lt (by simpa [Dclear, X, α] using hmain_le) hsmall

@[blueprint "lem:weighted-tail-case-mixed-first-estimate-at-peak"
  (statement := /-- At a sufficiently late peak $Q$ with $1\le\mu_{Q+1}$, the shifted first deterministic expression is smaller than $\varepsilon/2$ whenever the standard logarithmic-loss estimate holds at $Q$. -/)
  (proof := /-- The peak inequality gives the first-window ratio bound by \cref{lem:weighted-tail-case-exponential-sequence-first-window-bound}. The weighted window beginning at $Q+2-d$ is bounded above by $a_{Q+1}^{dW}$ using \cref{def:weighted-window-product} and \cref{def:is-weight-maximum}; hence its logarithm is at most $(dW)\log a_{Q+1}$. The supplied logarithmic-loss estimate then bounds the desired expression. -/)
  (title := /-- Pointwise first mixed-case deterministic bound -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_first_estimate_at_peak
    (d : ℕ) (w : ℕ → ℕ) (W : ℕ) (c : ℝ) (a : ℕ → ℕ) (η : ℝ)
    (Cexp ε : ℝ) (Q : ℕ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hW : is_weight_maximum d w W)
    (hc : 1 < c)
    (hroot : weighted_root_polynomial_value d w W c = 0)
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (hη_pos : 0 < η)
    (hCexp : 0 < Cexp)
    (hQd : d ≤ Q + 1)
    (hpeak : is_peak_for (root_scaled_log a c) delta_sequence Q)
    (hμ_one : 1 ≤ root_scaled_log a c (Q + 1))
    (hdecayQ : ∀ L : ℝ,
      0 ≤ L →
      ((((Q : ℝ) + 1) ^ 2 + 1) ^ 2 ≤ c ^ (Q + 1)) →
      c ^ (Q + 1) ≤ L →
      (Cexp * (((d * W : ℕ) : ℝ) ^ (1 + η))) * (L ^ (1 + η)) *
        Real.exp (-(L / ((((Q : ℝ) + 1) ^ 2 + 1)))) < ε / 2)
    (hquadQ : (((Q : ℝ) + 1) ^ 2 + 1) ^ 2 ≤ c ^ (Q + 1)) :
    (denominator_clearing_factor d W a (Q + 1 - d) : ℝ) *
        (Cexp * ((Real.log (weighted_window_product d w a (Q + 2 - d) : ℝ)) ^
          (1 + η)) / (weighted_window_product d w a (Q + 2 - d) : ℝ)) < ε / 2 := by
  have hW_pos : 0 < W := by
    have hd_pred : d - 1 < d := by omega
    have hw_le_W : w (d - 1) ≤ W := hW.1 (d - 1) hd_pred
    omega
  let Bwin : ℝ := (d * W : ℕ)
  have hBwin_pos : 0 < Bwin := by
    dsimp [Bwin]
    exact_mod_cast Nat.mul_pos hd hW_pos
  let K : ℝ := Cexp * Bwin ^ (1 + η)
  have hK_pos : 0 < K := by
    dsimp [K]
    exact mul_pos hCexp (Real.rpow_pos_of_pos hBwin_pos (1 + η))
  let X : ℝ := (weighted_window_product d w a (Q + 2 - d) : ℝ)
  let Dclear : ℝ := (denominator_clearing_factor d W a (Q + 1 - d) : ℝ)
  let Dq : ℝ := (((Q : ℝ) + 1) ^ 2 + 1)
  let L : ℝ := Real.log (a (Q + 1) : ℝ)
  have haQ_pos : 0 < (a (Q + 1) : ℝ) := by
    exact_mod_cast ha_pos (Q + 1)
  have haQ_one : (1 : ℝ) ≤ (a (Q + 1) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (ha_pos (Q + 1))
  have hDq_pos : 0 < Dq := by
    dsimp [Dq]
    positivity
  have hX_pos_nat : 0 < weighted_window_product d w a (Q + 2 - d) := by
    unfold weighted_window_product
    apply Finset.prod_pos
    intro j hj
    exact pow_pos (ha_pos (Q + 2 - d + j)) (w j)
  have hX_pos : 0 < X := by
    dsimp [X]
    exact_mod_cast hX_pos_nat
  have hX_one : 1 ≤ X := by
    dsimp [X]
    exact_mod_cast Nat.succ_le_of_lt hX_pos_nat
  have hfirst : Dclear / X ≤ Real.exp (-(L / Dq)) := by
    have hfirst_raw := weighted_tail_case_exponential_sequence_first_window_bound d w W c a Q
      hd hQd hW hwlast hc hroot ha_pos hpeak
    have hpow_eq : ((a (Q + 1) : ℝ) ^ (-(1 : ℝ) / Dq)) =
        Real.exp (-(L / Dq)) := by
      dsimp [L, Dq]
      rw [Real.rpow_def_of_pos haQ_pos]
      congr 1
      field_simp [hDq_pos.ne']
    simpa [Dclear, X, Dq, hpow_eq] using hfirst_raw
  have hX_le_nat :
      weighted_window_product d w a (Q + 2 - d) ≤ (a (Q + 1)) ^ (d * W) := by
    unfold weighted_window_product
    calc
      ∏ j ∈ Finset.range d, (a (Q + 2 - d + j)) ^ w j
          ≤ ∏ j ∈ Finset.range d, (a (Q + 1)) ^ W := by
            apply Finset.prod_le_prod
            · intro j hj
              exact Nat.zero_le _
            · intro j hj
              have hjlt : j < d := by simpa using hj
              have hidx : Q + 2 - d + j ≤ Q + 1 := by omega
              have ha_le : a (Q + 2 - d + j) ≤ a (Q + 1) := ha_mono hidx
              have hbase_pow : (a (Q + 2 - d + j)) ^ w j ≤ (a (Q + 1)) ^ w j :=
                Nat.pow_le_pow_left ha_le (w j)
              have hexp_pow : (a (Q + 1)) ^ w j ≤ (a (Q + 1)) ^ W :=
                Nat.pow_le_pow_right (ha_pos (Q + 1)) (hW.1 j hjlt)
              exact le_trans hbase_pow hexp_pow
      _ = (a (Q + 1)) ^ (W * d) := by
            simp [Finset.prod_const, pow_mul]
      _ = (a (Q + 1)) ^ (d * W) := by
            rw [Nat.mul_comm]
  have hX_le : X ≤ (a (Q + 1) : ℝ) ^ (d * W) := by
    dsimp [X]
    exact_mod_cast hX_le_nat
  have hlogX_nonneg : 0 ≤ Real.log X := Real.log_nonneg hX_one
  have hL_nonneg : 0 ≤ L := by
    dsimp [L]
    exact Real.log_nonneg haQ_one
  have hlogX_le : Real.log X ≤ Bwin * L := by
    have hlog_le := Real.log_le_log hX_pos hX_le
    have hlog_pow : Real.log ((a (Q + 1) : ℝ) ^ (d * W)) = Bwin * L := by
      dsimp [Bwin, L]
      rw [Real.log_pow]
    simpa [hlog_pow] using hlog_le
  have hc_pow_pos : 0 < c ^ (Q + 1) := by
    exact pow_pos (lt_trans zero_lt_one hc) (Q + 1)
  have hL_lower : c ^ (Q + 1) ≤ L := by
    unfold root_scaled_log at hμ_one
    have hmul := (le_div_iff₀ hc_pow_pos).1 hμ_one
    simpa [L, one_mul] using hmul
  have hsmall : K * (L ^ (1 + η)) * Real.exp (-(L / Dq)) < ε / 2 := by
    simpa [K, Bwin, Dq] using hdecayQ L hL_nonneg (by simpa [Dq] using hquadQ) hL_lower
  have hp_nonneg : 0 ≤ 1 + η := by linarith
  have hlog_pow_le : (Real.log X) ^ (1 + η) ≤ Bwin ^ (1 + η) * L ^ (1 + η) := by
    have htmp : (Real.log X) ^ (1 + η) ≤ (Bwin * L) ^ (1 + η) :=
      Real.rpow_le_rpow hlogX_nonneg hlogX_le hp_nonneg
    have hBL : (Bwin * L) ^ (1 + η) = Bwin ^ (1 + η) * L ^ (1 + η) := by
      rw [Real.mul_rpow hBwin_pos.le hL_nonneg]
    simpa [hBL] using htmp
  have hcoeff_le : Cexp * (Real.log X) ^ (1 + η) ≤ K * L ^ (1 + η) := by
    calc
      Cexp * (Real.log X) ^ (1 + η) ≤ Cexp * (Bwin ^ (1 + η) * L ^ (1 + η)) :=
        mul_le_mul_of_nonneg_left hlog_pow_le hCexp.le
      _ = K * L ^ (1 + η) := by
        dsimp [K]
        ring_nf
  have hcoeff_nonneg : 0 ≤ Cexp * (Real.log X) ^ (1 + η) := by
    exact mul_nonneg hCexp.le (Real.rpow_nonneg hlogX_nonneg _)
  have hexp_nonneg : 0 ≤ Real.exp (-(L / Dq)) := le_of_lt (Real.exp_pos _)
  have htarget_eq :
      Dclear * (Cexp * ((Real.log X) ^ (1 + η)) / X) =
        (Cexp * ((Real.log X) ^ (1 + η))) * (Dclear / X) := by
    field_simp [hX_pos.ne']
  have hmain_le :
      Dclear * (Cexp * ((Real.log X) ^ (1 + η)) / X) ≤
        K * L ^ (1 + η) * Real.exp (-(L / Dq)) := by
    rw [htarget_eq]
    calc
      (Cexp * (Real.log X) ^ (1 + η)) * (Dclear / X) ≤
          (Cexp * (Real.log X) ^ (1 + η)) * Real.exp (-(L / Dq)) :=
        mul_le_mul_of_nonneg_left hfirst hcoeff_nonneg
      _ ≤ (K * L ^ (1 + η)) * Real.exp (-(L / Dq)) :=
        mul_le_mul_of_nonneg_right hcoeff_le hexp_nonneg
      _ = K * L ^ (1 + η) * Real.exp (-(L / Dq)) := by ring
  exact lt_of_le_of_lt (by simpa [Dclear, X] using hmain_le) hsmall

@[blueprint "lem:weighted-tail-case-mixed-local-first-estimate-at-peak"
  (statement := /-- A local peak $Q$ relative to $[P,Q]$ gives the shifted first deterministic bound when the terminal height at $Q+1$ is large enough to absorb the clearing-factor prefix before $P$ and the corresponding half-loss estimate is already smaller than $\varepsilon/2$. -/)
  (proof := /-- Split the clearing factor from \cref{def:denominator-clearing-factor} into the prefix before $P$ and the block $P\le k\le Q$. The prefix is bounded by $\exp(WP^2)$ using monotonicity and the failure $a_P<e^P$. The local block divided by the first window is bounded by \cref{lem:weighted-local-peak-bound}. The height lower bound and the quadratic estimate imply $WP^2\le \log(a_{Q+1})/(2D_Q)$, so the ratio $D_{Q+1-d}/X_{Q+2-d}$ is at most $\exp(-\log(a_{Q+1})/(2D_Q))$. The usual logarithmic comparison $X_{Q+2-d}\le a_{Q+1}^{dW}$ and the supplied half-loss estimate then give the desired inequality. -/)
  (title := /-- Local first deterministic bound at a mixed peak -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_local_first_estimate_at_peak
    (d : ℕ) (w : ℕ → ℕ) (W : ℕ) (c : ℝ) (a : ℕ → ℕ) (η : ℝ)
    (Cexp ε : ℝ) (P Q : ℕ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hW : is_weight_maximum d w W)
    (hc : 1 < c)
    (hroot : weighted_root_polynomial_value d w W c = 0)
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (hη_pos : 0 < η)
    (hCexp : 0 < Cexp)
    (hQd : d ≤ Q + 1)
    (hPQ : P < Q)
    (hbad : (a P : ℝ) < Real.exp (P : ℝ))
    (hpeak : ∀ k : ℕ, P ≤ k → k ≤ Q →
      (1 + delta_sequence Q) * root_scaled_log a c k < root_scaled_log a c (Q + 1))
    (hheight_big : max 2 (2 * (W : ℝ)) ≤ root_scaled_log a c (Q + 1))
    (hquadQ : ((((Q : ℝ) + 1) ^ 2 + 1) ^ 2 ≤ c ^ (Q + 1)))
    (hsmall : (Cexp * (((d * W : ℕ) : ℝ) ^ (1 + η))) *
        ((Real.log (a (Q + 1) : ℝ)) ^ (1 + η)) *
          Real.exp (-(Real.log (a (Q + 1) : ℝ) /
            (2 * (((Q : ℝ) + 1) ^ 2 + 1)))) < ε / 2) :
    (denominator_clearing_factor d W a (Q + 1 - d) : ℝ) *
        (Cexp * ((Real.log (weighted_window_product d w a (Q + 2 - d) : ℝ)) ^
          (1 + η)) / (weighted_window_product d w a (Q + 2 - d) : ℝ)) < ε / 2 := by
  have hW_pos : 0 < W := by
    have hd_pred : d - 1 < d := by omega
    have hw_le_W : w (d - 1) ≤ W := hW.1 (d - 1) hd_pred
    omega
  let Bwin : ℝ := (d * W : ℕ)
  have hBwin_pos : 0 < Bwin := by
    dsimp [Bwin]
    exact_mod_cast Nat.mul_pos hd hW_pos
  let K : ℝ := Cexp * Bwin ^ (1 + η)
  let X : ℝ := (weighted_window_product d w a (Q + 2 - d) : ℝ)
  let Dclear : ℝ := (denominator_clearing_factor d W a (Q + 1 - d) : ℝ)
  let Dq : ℝ := (((Q : ℝ) + 1) ^ 2 + 1)
  let L : ℝ := Real.log (a (Q + 1) : ℝ)
  have hc_pos : 0 < c := lt_trans zero_lt_one hc
  have haQ_pos : 0 < (a (Q + 1) : ℝ) := by exact_mod_cast ha_pos (Q + 1)
  have haQ_one : (1 : ℝ) ≤ (a (Q + 1) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (ha_pos (Q + 1))
  have hDq_pos : 0 < Dq := by dsimp [Dq]; positivity
  have hX_pos_nat : 0 < weighted_window_product d w a (Q + 2 - d) := by
    unfold weighted_window_product
    apply Finset.prod_pos
    intro j hj
    exact pow_pos (ha_pos (Q + 2 - d + j)) (w j)
  have hX_pos : 0 < X := by dsimp [X]; exact_mod_cast hX_pos_nat
  have hX_one : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.succ_le_of_lt hX_pos_nat
  have hclear : Q + 1 - d + d = Q + 1 := Nat.sub_add_cancel hQd
  let Prefix : ℝ := ∏ k ∈ Finset.range P, ((a k : ℝ) ^ W)
  let Block : ℝ := (∏ k ∈ Finset.range (Q + 1 - P), (a (P + k) : ℝ)) ^ W
  have hD_split : Dclear = Prefix * Block := by
    have hsplit := Finset.prod_range_mul_prod_Ico (fun k : ℕ => ((a k : ℝ) ^ W))
      (show P ≤ Q + 1 by omega)
    have hblock : (∏ k ∈ Finset.Ico P (Q + 1), ((a k : ℝ) ^ W)) = Block := by
      rw [Finset.prod_Ico_eq_prod_range]
      dsimp [Block]
      rw [Finset.prod_pow]
    have hD_real : Dclear = ∏ k ∈ Finset.range (Q + 1), ((a k : ℝ) ^ W) := by
      dsimp [Dclear]
      simp [denominator_clearing_factor, hclear]
    rw [hD_real]
    dsimp [Prefix]
    calc
      (∏ k ∈ Finset.range (Q + 1), ((a k : ℝ) ^ W)) =
          (∏ k ∈ Finset.range P, ((a k : ℝ) ^ W)) *
            ∏ k ∈ Finset.Ico P (Q + 1), ((a k : ℝ) ^ W) := by
            rw [← hsplit]
      _ = (∏ k ∈ Finset.range P, ((a k : ℝ) ^ W)) * Block := by rw [hblock]
  have hPrefix_le : Prefix ≤ Real.exp ((W : ℝ) * (P : ℝ) ^ 2) := by
    calc
      Prefix ≤ ∏ k ∈ Finset.range P, ((Real.exp (P : ℝ)) ^ W) := by
        dsimp [Prefix]
        apply Finset.prod_le_prod
        · intro k hk
          positivity
        · intro k hk
          have hk_le : k ≤ P := by simp at hk; omega
          have hak_le : (a k : ℝ) ≤ (a P : ℝ) := by exact_mod_cast ha_mono hk_le
          have hak_exp : (a k : ℝ) ≤ Real.exp (P : ℝ) := le_trans hak_le (le_of_lt hbad)
          exact pow_le_pow_left₀ (by positivity) hak_exp W
      _ = ((Real.exp (P : ℝ)) ^ W) ^ P := by simp
      _ = Real.exp ((W : ℝ) * (P : ℝ) ^ 2) := by
        have h1 : (Real.exp (P : ℝ)) ^ W = Real.exp ((W : ℝ) * (P : ℝ)) := by
          simpa [mul_comm] using (Real.exp_nat_mul (P : ℝ) W).symm
        rw [h1]
        have h2 : (Real.exp ((W : ℝ) * (P : ℝ))) ^ P =
            Real.exp ((P : ℝ) * ((W : ℝ) * (P : ℝ))) := by
          simpa [mul_comm] using (Real.exp_nat_mul ((W : ℝ) * (P : ℝ)) P).symm
        rw [h2]
        ring_nf
  have hlocal : Block / X ≤ Real.exp (-(L / Dq)) := by
    have hN : (Q + 2 - d) + d = Q + 2 := by
      exact Nat.sub_add_cancel (Nat.le_trans hQd (Nat.le_succ (Q + 1)))
    have hraw := weighted_local_peak_bound d w W c a P Q (Q + 2 - d)
      hd (Nat.le_of_lt hPQ) hN hW hwlast hc hroot ha_pos hpeak
    have hpow_eq : ((a (Q + 1) : ℝ) ^ (-(1 : ℝ) / Dq)) = Real.exp (-(L / Dq)) := by
      dsimp [L, Dq]
      rw [Real.rpow_def_of_pos haQ_pos]
      congr 1
      field_simp [hDq_pos.ne']
    simpa [Block, X, Dq, hpow_eq] using hraw
  have hD_ratio : Dclear / X = Prefix * (Block / X) := by
    rw [hD_split]
    field_simp [hX_pos.ne']
  have hL_nonneg : 0 ≤ L := by dsimp [L]; exact Real.log_nonneg haQ_one
  have hcpow_pos : 0 < c ^ (Q + 1) := pow_pos hc_pos (Q + 1)
  have hheight_two : 2 ≤ root_scaled_log a c (Q + 1) := le_trans (le_max_left _ _) hheight_big
  have hheight_W : 2 * (W : ℝ) ≤ root_scaled_log a c (Q + 1) := le_trans (le_max_right _ _) hheight_big
  have hL_lower_two : 2 * c ^ (Q + 1) ≤ L := by
    unfold root_scaled_log at hheight_two
    have hmul := (le_div_iff₀ hcpow_pos).1 hheight_two
    simpa [L, mul_comm, mul_left_comm, mul_assoc] using hmul
  have hL_lower_W : (2 * (W : ℝ)) * c ^ (Q + 1) ≤ L := by
    unfold root_scaled_log at hheight_W
    have hmul := (le_div_iff₀ hcpow_pos).1 hheight_W
    simpa [L, mul_comm, mul_left_comm, mul_assoc] using hmul
  have hP_sq_le : (P : ℝ) ^ 2 ≤ ((Q : ℝ) + 1) ^ 2 := by
    have hPQle : (P : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.le_of_lt hPQ
    have hQ_le_Q1 : (Q : ℝ) ≤ (Q : ℝ) + 1 := by norm_num
    have hP_nonneg : 0 ≤ (P : ℝ) := by positivity
    have hQ1_nonneg : 0 ≤ (Q : ℝ) + 1 := by positivity
    have hP_le_Q1 : (P : ℝ) ≤ (Q : ℝ) + 1 := le_trans hPQle hQ_le_Q1
    have hmul := mul_le_mul hP_le_Q1 hP_le_Q1 hP_nonneg hQ1_nonneg
    simpa [pow_two] using hmul
  have hDq_ge_sq : ((Q : ℝ) + 1) ^ 2 ≤ Dq := by dsimp [Dq]; linarith
  have hprefix_absorb : (W : ℝ) * (P : ℝ) ^ 2 ≤ L / (2 * Dq) := by
    have hleft_le : (2 * Dq) * ((W : ℝ) * (P : ℝ) ^ 2) ≤ (2 * (W : ℝ)) * c ^ (Q + 1) := by
      have hstep1 : (P : ℝ) ^ 2 ≤ Dq := le_trans hP_sq_le hDq_ge_sq
      have hmul1 : (W : ℝ) * (P : ℝ) ^ 2 ≤ (W : ℝ) * Dq :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
      have hstep2 : (2 * Dq) * ((W : ℝ) * (P : ℝ) ^ 2) ≤ (2 * Dq) * ((W : ℝ) * Dq) :=
        mul_le_mul_of_nonneg_left hmul1 (by positivity)
      have hquad_nonneg : 0 ≤ Dq ^ 2 := by positivity
      have hstep3 : (2 * Dq) * ((W : ℝ) * Dq) = (2 * (W : ℝ)) * Dq ^ 2 := by ring
      have hstep4 : (2 * (W : ℝ)) * Dq ^ 2 ≤ (2 * (W : ℝ)) * c ^ (Q + 1) := by
        exact mul_le_mul_of_nonneg_left (by simpa [Dq] using hquadQ) (by positivity)
      exact le_trans hstep2 (by simpa [hstep3] using hstep4)
    have hleft_le_L : (2 * Dq) * ((W : ℝ) * (P : ℝ) ^ 2) ≤ L := le_trans hleft_le hL_lower_W
    have hleft_le_L' : ((W : ℝ) * (P : ℝ) ^ 2) * (2 * Dq) ≤ L := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hleft_le_L
    exact (le_div_iff₀ (by positivity : 0 < 2 * Dq)).2 hleft_le_L'
  have hfirst : Dclear / X ≤ Real.exp (-(L / (2 * Dq))) := by
    calc
      Dclear / X = Prefix * (Block / X) := hD_ratio
      _ ≤ Real.exp ((W : ℝ) * (P : ℝ) ^ 2) * Real.exp (-(L / Dq)) := by
        exact mul_le_mul hPrefix_le hlocal (by positivity) (by positivity)
      _ = Real.exp (((W : ℝ) * (P : ℝ) ^ 2) - L / Dq) := by
        rw [← Real.exp_add]
        ring_nf
      _ ≤ Real.exp (-(L / (2 * Dq))) := by
        apply Real.exp_le_exp.mpr
        have hhalf : L / (2 * Dq) + L / (2 * Dq) = L / Dq := by field_simp [hDq_pos.ne']; ring
        nlinarith [hprefix_absorb]
  have hX_le_nat : weighted_window_product d w a (Q + 2 - d) ≤ (a (Q + 1)) ^ (d * W) := by
    unfold weighted_window_product
    calc
      ∏ j ∈ Finset.range d, (a (Q + 2 - d + j)) ^ w j
          ≤ ∏ j ∈ Finset.range d, (a (Q + 1)) ^ W := by
            apply Finset.prod_le_prod
            · intro j hj
              exact Nat.zero_le _
            · intro j hj
              have hjlt : j < d := by simpa using hj
              have hidx : Q + 2 - d + j ≤ Q + 1 := by omega
              have ha_le : a (Q + 2 - d + j) ≤ a (Q + 1) := ha_mono hidx
              have hbase_pow : (a (Q + 2 - d + j)) ^ w j ≤ (a (Q + 1)) ^ w j := Nat.pow_le_pow_left ha_le (w j)
              have hexp_pow : (a (Q + 1)) ^ w j ≤ (a (Q + 1)) ^ W := Nat.pow_le_pow_right (ha_pos (Q + 1)) (hW.1 j hjlt)
              exact le_trans hbase_pow hexp_pow
      _ = (a (Q + 1)) ^ (W * d) := by simp [Finset.prod_const, pow_mul]
      _ = (a (Q + 1)) ^ (d * W) := by rw [Nat.mul_comm]
  have hX_le : X ≤ (a (Q + 1) : ℝ) ^ (d * W) := by dsimp [X]; exact_mod_cast hX_le_nat
  have hlogX_nonneg : 0 ≤ Real.log X := Real.log_nonneg hX_one
  have hlogX_le : Real.log X ≤ Bwin * L := by
    have hlog_le := Real.log_le_log hX_pos hX_le
    have hlog_pow : Real.log ((a (Q + 1) : ℝ) ^ (d * W)) = Bwin * L := by
      dsimp [Bwin, L]
      rw [Real.log_pow]
    simpa [hlog_pow] using hlog_le
  have hp_nonneg : 0 ≤ 1 + η := by linarith
  have hlog_pow_le : (Real.log X) ^ (1 + η) ≤ Bwin ^ (1 + η) * L ^ (1 + η) := by
    have htmp : (Real.log X) ^ (1 + η) ≤ (Bwin * L) ^ (1 + η) := Real.rpow_le_rpow hlogX_nonneg hlogX_le hp_nonneg
    have hBL : (Bwin * L) ^ (1 + η) = Bwin ^ (1 + η) * L ^ (1 + η) := by rw [Real.mul_rpow hBwin_pos.le hL_nonneg]
    simpa [hBL] using htmp
  have hcoeff_le : Cexp * (Real.log X) ^ (1 + η) ≤ K * L ^ (1 + η) := by
    calc
      Cexp * (Real.log X) ^ (1 + η) ≤ Cexp * (Bwin ^ (1 + η) * L ^ (1 + η)) := mul_le_mul_of_nonneg_left hlog_pow_le hCexp.le
      _ = K * L ^ (1 + η) := by dsimp [K]; ring
  have hcoeff_nonneg : 0 ≤ Cexp * (Real.log X) ^ (1 + η) := by
    exact mul_nonneg hCexp.le (Real.rpow_nonneg hlogX_nonneg _)
  have hexp_nonneg : 0 ≤ Real.exp (-(L / (2 * Dq))) := le_of_lt (Real.exp_pos _)
  have htarget_eq : Dclear * (Cexp * ((Real.log X) ^ (1 + η)) / X) =
      (Cexp * ((Real.log X) ^ (1 + η))) * (Dclear / X) := by
    field_simp [hX_pos.ne']
  have hmain_le : Dclear * (Cexp * ((Real.log X) ^ (1 + η)) / X) ≤
      K * L ^ (1 + η) * Real.exp (-(L / (2 * Dq))) := by
    rw [htarget_eq]
    calc
      (Cexp * (Real.log X) ^ (1 + η)) * (Dclear / X) ≤
          (Cexp * (Real.log X) ^ (1 + η)) * Real.exp (-(L / (2 * Dq))) := mul_le_mul_of_nonneg_left hfirst hcoeff_nonneg
      _ ≤ (K * L ^ (1 + η)) * Real.exp (-(L / (2 * Dq))) := mul_le_mul_of_nonneg_right hcoeff_le hexp_nonneg
      _ = K * L ^ (1 + η) * Real.exp (-(L / (2 * Dq))) := by ring
  exact lt_of_le_of_lt (by simpa [Dclear, X, K, Bwin, L, Dq] using hmain_le) (by simpa [K, Bwin, L, Dq] using hsmall)

@[blueprint "lem:weighted-tail-case-mixed-residual-bound-small"
  (statement := /-- Assume the weighted irrationality hypotheses for $d,w,W,c,a,b,\eta,\tau$ and the mixed sequence case. For every $C_{\exp}>0$, $C_{\mathrm{poly}}>0$, and $\varepsilon>0$, there are arbitrarily large natural numbers $Q$ for which there exist $A\in\mathbb R$ and $P,R\in\mathbb N$ with $1\le A$ and $P<Q\le R$ such that every $k\in\mathbb N$ with $Q+2-d\le k\le R+1-d$ satisfies $\exp(k)\le X_k$, and such that the two shifted estimates
  \[
    D_{Q+1-d}\,C_{\exp}{(\log X_{Q+2-d})^{1+\eta}\over X_{Q+2-d}}< {\varepsilon\over 2},
    \qquad
    D_{Q+1-d}{C_{\mathrm{poly}}\over X_{R+2-d}^{(\tau-\eta)/(1+\tau)}}< {\varepsilon\over 2}
  \]
  both hold, where $X_n$ denotes the start-indexed weighted window product and $D_{Q+1-d}$ denotes the shifted clearing factor. -/)
  (proof := /-- Choose $M$ by the exponent condition in \cref{lem:weighted-tail-case-mixed-eventual-window-growth}, then apply \cref{lem:weighted-tail-case-mixed-failure-seed-eventually} and \cref{lem:weighted-tail-case-mixed-delta-product-bounded} to obtain a bounded two-point seed and bounded delta products. The logarithmic-loss and quadratic estimates from \cref{lem:weighted-tail-case-exponential-sequence-log-loss-eventually-small} and \cref{lem:weighted-tail-case-exponential-sequence-quadratic-square-eventually-le-exp} are made eventual, and \cref{lem:weighted-tail-case-mixed-high-last-exponential-failure} supplies a sufficiently high terminal peak after all thresholds. If the last failure is before this terminal peak, apply \cref{lem:weighted-tail-case-mixed-local-peak-from-seed} to the rescaled heights to choose $Q$ with enough height and bounded preceding heights; then \cref{lem:weighted-tail-case-mixed-local-first-estimate-at-peak}, \cref{lem:weighted-tail-case-mixed-residual-estimate-of-high-peak}, and \cref{lem:weighted-tail-case-mixed-window-exp-lower-of-entries} give the two deterministic estimates and the translated window lower bound. If the last failure is itself the terminal peak, take $Q=R$ and use \cref{lem:weighted-tail-case-mixed-first-estimate-at-peak} for the first estimate, while \cref{lem:weighted-tail-case-mixed-residual-estimate-of-high-peak} gives the residual estimate and the translated window interval is empty. -/)
  (title := /-- Simultaneous mixed-case deterministic bounds -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_residual_bound_small (d : ℕ) (w : ℕ → ℕ) (W : ℕ)
    (c : ℝ) (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ)
    (hcase : mixed_sequence_case d w W a η τ) :
    ∀ Cexp Cpoly ε : ℝ, 0 < Cexp → 0 < Cpoly → 0 < ε →
      Filter.Frequently
        (fun Q : ℕ =>
          ∃ A : ℝ, 1 ≤ A ∧ ∃ P R : ℕ, P < Q ∧ Q ≤ R ∧
            (∀ k : ℕ, Q + 2 - d ≤ k → k ≤ R + 1 - d →
              Real.exp (k : ℝ) ≤ (weighted_window_product d w a k : ℝ)) ∧
            (denominator_clearing_factor d W a (Q + 1 - d) : ℝ) *
                (Cexp * ((Real.log (weighted_window_product d w a (Q + 2 - d) : ℝ)) ^
                  (1 + η)) / (weighted_window_product d w a (Q + 2 - d) : ℝ)) < ε / 2 ∧
            (denominator_clearing_factor d W a (Q + 1 - d) : ℝ) *
                (Cpoly /
                  ((weighted_window_product d w a (R + 2 - d) : ℝ) ^
                    polynomial_tail_exponent η τ)) < ε / 2)
        atTop := by
  classical
  have h_all := h
  have hcase_all := hcase
  rcases h with ⟨hd, hwlast, hW, hc, hroot, _, ha_pos, _, ha_mono,
    hη_pos, hητ, _, _, _⟩
  intro Cexp Cpoly ε hCexp hCpoly hε
  have hτ_pos : 0 < τ := lt_trans hη_pos hητ
  have hτ_one_pos : 0 < 1 + τ := by linarith
  let α : ℝ := polynomial_tail_exponent η τ
  have hα_pos : 0 < α := by
    dsimp [α, polynomial_tail_exponent]
    exact div_pos (sub_pos.mpr hητ) hτ_one_pos
  have hβ_pos : 0 < polynomial_tail_exponent η τ / 2 := by
    exact half_pos (by simpa [α] using hα_pos)
  have hone_div_event : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) / (n : ℝ) ≤ polynomial_tail_exponent η τ / 2 := by
    exact (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hβ_pos
  obtain ⟨Ndiv, hNdiv⟩ := Filter.eventually_atTop.mp hone_div_event
  let M : ℕ := max Ndiv 1
  have hM_pos : 0 < M := by
    dsimp [M]
    omega
  have hM_bound : (1 : ℝ) / (M : ℝ) ≤ polynomial_tail_exponent η τ / 2 := by
    exact hNdiv M (by dsimp [M]; exact le_max_left _ _)
  have hgrowth_event : ∀ᶠ N : ℕ in atTop,
      (weighted_window_product d w a (N + 1) : ℝ) <
        ((denominator_clearing_factor d W a N : ℝ) ^ M) :=
    weighted_tail_case_mixed_eventual_window_growth d w W c a b η τ h_all hcase_all
      M hM_pos hM_bound
  rcases weighted_tail_case_mixed_failure_seed_eventually d w W M c a hd hwlast
      ha_pos ha_mono hc hM_pos hgrowth_event with
    ⟨Bseed, hBseed_one, hseed_event⟩
  rcases weighted_tail_case_mixed_delta_product_bounded with ⟨Cdelta, hCdelta_one, hCdelta_bound⟩
  have hW_pos : 0 < W := by
    have hd_pred : d - 1 < d := by omega
    have hw_le_W : w (d - 1) ≤ W := hW.1 (d - 1) hd_pred
    omega
  let Tfirst : ℝ := max 2 (2 * (W : ℝ))
  have hTfirst_pos : 0 < Tfirst := by
    dsimp [Tfirst]
    exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hTfirst_one : 1 ≤ Tfirst := by
    dsimp [Tfirst]
    exact le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_left _ _)
  have hTfirst_big : max 2 (2 * (W : ℝ)) ≤ Tfirst := by rfl
  let Bscaled : ℝ := max 1 (Bseed / Tfirst)
  have hBscaled_one : 1 ≤ Bscaled := by dsimp [Bscaled]; exact le_max_left _ _
  have hBscaled_nonneg : 0 ≤ Bscaled := le_trans zero_le_one hBscaled_one
  have hBseed_le_scaled : Bseed ≤ Tfirst * Bscaled := by
    have hle : Bseed / Tfirst ≤ Bscaled := by dsimp [Bscaled]; exact le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle hTfirst_pos.le
    field_simp [hTfirst_pos.ne'] at hmul
    simpa [mul_comm] using hmul
  let A0 : ℝ := Tfirst * Bscaled * Cdelta
  have hA0_one : 1 ≤ A0 := by
    dsimp [A0]
    nlinarith [mul_le_mul hTfirst_one hBscaled_one zero_le_one hTfirst_pos.le,
      hCdelta_one]
  have hA0_nonneg : 0 ≤ A0 := le_trans zero_le_one hA0_one
  have hBseed_le_A0 : Bseed ≤ A0 := by
    dsimp [A0]
    have hmul := mul_le_mul_of_nonneg_right hBseed_le_scaled (le_trans zero_le_one hCdelta_one)
    nlinarith [hCdelta_one]
  let Bwin : ℝ := (d * W : ℕ)
  have hBwin_pos : 0 < Bwin := by
    dsimp [Bwin]
    exact_mod_cast Nat.mul_pos hd hW_pos
  let Kexp : ℝ := Cexp * Bwin ^ (1 + η)
  have hKexp_pos : 0 < Kexp := by
    dsimp [Kexp]
    exact mul_pos hCexp (Real.rpow_pos_of_pos hBwin_pos (1 + η))
  let Khalf : ℝ := Kexp * (2 : ℝ) ^ (1 + η)
  have hKhalf_pos : 0 < Khalf := by
    dsimp [Khalf]
    exact mul_pos hKexp_pos (Real.rpow_pos_of_pos (by norm_num) (1 + η))
  have hdecay := weighted_tail_case_exponential_sequence_log_loss_eventually_small
    η Kexp c hη_pos.le hKexp_pos hc (ε / 2) (by linarith)
  have hdecayHalf := weighted_tail_case_exponential_sequence_log_loss_eventually_small
    η Khalf c hη_pos.le hKhalf_pos hc (ε / 2) (by linarith)
  have hquad := weighted_tail_case_exponential_sequence_quadratic_square_eventually_le_exp c hc
  let Kclear : ℝ := (W : ℝ) * (1 + A0 / (c - 1))
  let H : ℝ := max Tfirst ((Kclear + 2) / α)
  have hH_pos : 0 < H := by
    dsimp [H]
    exact lt_of_lt_of_le hTfirst_pos (le_max_left _ _)
  have hH_one : 1 ≤ H := by
    dsimp [H]
    exact le_trans hTfirst_one (le_max_left _ _)
  have hTfirst_le_H : Tfirst ≤ H := by dsimp [H]; exact le_max_left _ _
  have hKclear_big : Kclear + 1 ≤ polynomial_tail_exponent η τ * H := by
    have hratio_le : (Kclear + 2) / α ≤ H := by
      dsimp [H]
      exact le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left hratio_le hα_pos.le
    have hmul' : Kclear + 2 ≤ α * H := by
      field_simp [hα_pos.ne'] at hmul
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
    have hKclear_le : Kclear + 1 ≤ α * H := by linarith
    simpa [α] using hKclear_le
  have hpow_tend : Tendsto (fun R : ℕ => c ^ (R + 1)) atTop atTop := by
    exact (tendsto_pow_atTop_atTop_of_one_lt hc).comp (tendsto_add_atTop_nat 1)
  have hres_tend : Tendsto (fun R : ℕ => Cpoly * Real.exp (-(c ^ (R + 1)))) atTop (𝓝 0) := by
    have hbase := Real.tendsto_exp_neg_atTop_nhds_zero.comp hpow_tend
    simpa using hbase.const_mul Cpoly
  have hres_event : ∀ᶠ R : ℕ in atTop,
      Cpoly * Real.exp (-(c ^ (R + 1))) < ε / 2 :=
    hres_tend.eventually_lt_const (by linarith)
  obtain ⟨Nseed, hNseed⟩ := Filter.eventually_atTop.mp hseed_event
  obtain ⟨Ndecay, hNdecay⟩ := Filter.eventually_atTop.mp hdecay
  obtain ⟨NdecayHalf, hNdecayHalf⟩ := Filter.eventually_atTop.mp hdecayHalf
  obtain ⟨Nquad, hNquad⟩ := Filter.eventually_atTop.mp hquad
  obtain ⟨Nres, hNres⟩ := Filter.eventually_atTop.mp hres_event
  rw [Filter.frequently_atTop]
  intro N₀
  let Nlate : ℕ := max N₀ (max Nseed (max Ndecay (max NdecayHalf (max Nquad (max Nres d)))))
  have hN₀_le : N₀ ≤ Nlate := by dsimp [Nlate]; omega
  have hNseed_le : Nseed ≤ Nlate := by dsimp [Nlate]; omega
  have hNdecay_le : Ndecay ≤ Nlate := by dsimp [Nlate]; omega
  have hNdecayHalf_le : NdecayHalf ≤ Nlate := by dsimp [Nlate]; omega
  have hNquad_le : Nquad ≤ Nlate := by dsimp [Nlate]; omega
  have hNres_le : Nres ≤ Nlate := by dsimp [Nlate]; omega
  have hd_le_Nlate : d ≤ Nlate := by dsimp [Nlate]; omega
  rcases weighted_tail_case_mixed_high_last_exponential_failure d w W c a b η τ
      h_all hcase_all H hH_pos Nlate with
    ⟨R, hNlate_R, hRpeak, hRheight, Pbad, hNlate_P, hPbad_R, hPbad_bad, hentries⟩
  have hPbad_seed_ge : Nseed ≤ Pbad := le_trans hNseed_le hNlate_P
  have hPbad_decay_ge : Ndecay ≤ Pbad := le_trans hNdecay_le hNlate_P
  have hPbad_decayHalf_ge : NdecayHalf ≤ Pbad := le_trans hNdecayHalf_le hNlate_P
  have hPbad_quad_ge : Nquad ≤ Pbad := le_trans hNquad_le hNlate_P
  have hR_res_ge : Nres ≤ R := le_trans hNres_le hNlate_R
  have hPbad_d : d ≤ Pbad + 1 := by omega
  rcases hNseed Pbad hPbad_seed_ge hPbad_bad hPbad_d with ⟨hμPbad, hμPbad1⟩
  have hR_one : 1 ≤ root_scaled_log a c (R + 1) := le_trans hH_one hRheight
  by_cases hPbad_lt_R : Pbad < R
  · have hPbad1_R : Pbad + 1 ≤ R := by omega
    have hseed_interval : ∀ k : ℕ, Pbad ≤ k → k ≤ Pbad + 1 →
        root_scaled_log a c k / Tfirst ≤ Bscaled := by
      intro k hkP hkP1
      have hμk : root_scaled_log a c k ≤ Bseed := by
        by_cases hk : k = Pbad
        · simpa [hk] using hμPbad
        · have hk1 : k = Pbad + 1 := by omega
          simpa [hk1] using hμPbad1
      exact le_trans (div_le_div_of_nonneg_right hμk hTfirst_pos.le)
        (by dsimp [Bscaled]; exact le_max_right _ _)
    have hRlocal : ∀ k : ℕ, Pbad ≤ k → k ≤ R →
        (1 + delta_sequence R) * (root_scaled_log a c k / Tfirst) <
          root_scaled_log a c (R + 1) / Tfirst := by
      intro k _ hkR
      have hlt := hRpeak k hkR
      have hdiv := div_lt_div_of_pos_right hlt hTfirst_pos
      calc
        (1 + delta_sequence R) * (root_scaled_log a c k / Tfirst) =
            ((1 + delta_sequence R) * root_scaled_log a c k) / Tfirst := by ring
        _ < root_scaled_log a c (R + 1) / Tfirst := hdiv
    have hR_scaled_one : 1 ≤ root_scaled_log a c (R + 1) / Tfirst := by
      exact (le_div_iff₀ hTfirst_pos).2 (by simpa using le_trans hTfirst_le_H hRheight)
    rcases weighted_tail_case_mixed_local_peak_from_seed
        (fun n : ℕ => root_scaled_log a c n / Tfirst)
        Pbad R (Pbad + 1) Bscaled Cdelta (by omega) hPbad1_R hBscaled_one
        hCdelta_bound hseed_interval hRlocal hR_scaled_one with
      ⟨Q, hPbad_Q, hQ_R, hμ_bound_raw, hQpeak, hQone⟩
    have hQ_ge_N₀ : N₀ ≤ Q := le_trans hN₀_le (le_trans hNlate_P (Nat.le_of_lt hPbad_Q))
    have hQd : d ≤ Q + 1 := by omega
    have hQ_decay_ge : Ndecay ≤ Q := le_trans hPbad_decay_ge (Nat.le_of_lt hPbad_Q)
    have hQ_decayHalf_ge : NdecayHalf ≤ Q := le_trans hPbad_decayHalf_ge (Nat.le_of_lt hPbad_Q)
    have hQ_quad_ge : Nquad ≤ Q := le_trans hPbad_quad_ge (Nat.le_of_lt hPbad_Q)
    have hdecayQ := hNdecay Q hQ_decay_ge
    have hdecayHalfQ := hNdecayHalf Q hQ_decayHalf_ge
    have hquadQ := hNquad Q hQ_quad_ge
    have hpolyQ : (((Q : ℝ) + 1) ^ 2) ≤ c ^ (Q + 1) := by
      have hnonneg : 0 ≤ ((Q : ℝ) + 1) ^ 2 := by positivity
      nlinarith [hquadQ]
    have hμ_bound_A0 : ∀ k : ℕ, Pbad ≤ k → k ≤ Q → root_scaled_log a c k ≤ A0 := by
      intro k hkP hkQ
      have hscaled := hμ_bound_raw k hkP hkQ
      have hmul := mul_le_mul_of_nonneg_left hscaled hTfirst_pos.le
      field_simp [hTfirst_pos.ne'] at hmul
      simpa [A0, mul_assoc] using hmul
    have hQpeak_local : ∀ k : ℕ, Pbad ≤ k → k ≤ Q →
        (1 + delta_sequence Q) * root_scaled_log a c k < root_scaled_log a c (Q + 1) := by
      intro k hkP hkQ
      have hscaled := hQpeak k hkP hkQ
      have hmul := mul_lt_mul_of_pos_right hscaled hTfirst_pos
      field_simp [hTfirst_pos.ne'] at hmul
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
    have hTfirst_le_Qheight : Tfirst ≤ root_scaled_log a c (Q + 1) := by
      simpa using (le_div_iff₀ hTfirst_pos).1 hQone
    have hQheight_big : max 2 (2 * (W : ℝ)) ≤ root_scaled_log a c (Q + 1) :=
      le_trans hTfirst_big hTfirst_le_Qheight
    have hlocal_half_small :
        (Cexp * (((d * W : ℕ) : ℝ) ^ (1 + η))) *
          ((Real.log (a (Q + 1) : ℝ)) ^ (1 + η)) *
            Real.exp (-(Real.log (a (Q + 1) : ℝ) /
              (2 * (((Q : ℝ) + 1) ^ 2 + 1)))) < ε / 2 := by
      let Lq : ℝ := Real.log (a (Q + 1) : ℝ)
      let Dq : ℝ := (((Q : ℝ) + 1) ^ 2 + 1)
      have hDq_pos : 0 < Dq := by dsimp [Dq]; positivity
      have haQ_pos : 0 < (a (Q + 1) : ℝ) := by exact_mod_cast ha_pos (Q + 1)
      have haQ_one : (1 : ℝ) ≤ (a (Q + 1) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (ha_pos (Q + 1))
      have hLq_nonneg : 0 ≤ Lq := by dsimp [Lq]; exact Real.log_nonneg haQ_one
      have hcpow_pos : 0 < c ^ (Q + 1) := pow_pos (lt_trans zero_lt_one hc) (Q + 1)
      have hheight_two : 2 ≤ root_scaled_log a c (Q + 1) := le_trans (le_max_left _ _) hQheight_big
      have hL_lower_two : 2 * c ^ (Q + 1) ≤ Lq := by
        unfold root_scaled_log at hheight_two
        have hmul := (le_div_iff₀ hcpow_pos).1 hheight_two
        simpa [Lq, mul_comm, mul_left_comm, mul_assoc] using hmul
      have hhalf_nonneg : 0 ≤ Lq / 2 := by positivity
      have hhalf_lower : c ^ (Q + 1) ≤ Lq / 2 := by
        exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by simpa [mul_comm] using hL_lower_two)
      have hraw := hdecayHalfQ (Lq / 2) hhalf_nonneg hquadQ hhalf_lower
      have hp_nonneg : 0 ≤ 1 + η := by linarith
      have hpow_half : (2 : ℝ) ^ (1 + η) * (Lq / 2) ^ (1 + η) = Lq ^ (1 + η) := by
        have hmul : (2 : ℝ) * (Lq / 2) = Lq := by ring
        calc
          (2 : ℝ) ^ (1 + η) * (Lq / 2) ^ (1 + η) = ((2 : ℝ) * (Lq / 2)) ^ (1 + η) := by
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hhalf_nonneg]
          _ = Lq ^ (1 + η) := by rw [hmul]
      have hdiv : (Lq / 2) / Dq = Lq / (2 * Dq) := by
        field_simp [hDq_pos.ne']
      simpa [Khalf, Kexp, Bwin, Lq, Dq, hpow_half, hdiv, mul_comm, mul_left_comm,
        mul_assoc] using hraw
    have hfirst_small := weighted_tail_case_mixed_local_first_estimate_at_peak d w W c a η Cexp ε Pbad Q
      hd hwlast hW hc hroot ha_pos ha_mono hη_pos hCexp hQd hPbad_Q hPbad_bad
      hQpeak_local hQheight_big hquadQ hlocal_half_small
    have hres_small := weighted_tail_case_mixed_residual_estimate_of_high_peak d w W c a η τ
      Cpoly ε A0 H Pbad Q R hd hwlast ha_pos ha_mono hc hη_pos hητ hCpoly
      hA0_nonneg hQd (Nat.le_of_lt hPbad_Q) hQ_R hPbad_bad hμ_bound_A0 hRheight
      hpolyQ hKclear_big (hNres R hR_res_ge)
    refine ⟨Q, hQ_ge_N₀, A0, hA0_one, Pbad, R, hPbad_Q, hQ_R, ?_, hfirst_small, hres_small⟩
    intro k hk_low hk_high
    exact weighted_tail_case_mixed_window_exp_lower_of_entries d w a Pbad Q R k
      hd hwlast ha_pos hPbad_Q hQd hentries hk_low hk_high
  · have hPbad_eq_R : Pbad = R := by omega
    subst R
    have hQd : d ≤ Pbad + 1 := hPbad_d
    have hQ_decay_ge : Ndecay ≤ Pbad := hPbad_decay_ge
    have hQ_quad_ge : Nquad ≤ Pbad := hPbad_quad_ge
    have hR_res_ge' : Nres ≤ Pbad := by simpa using hR_res_ge
    have hdecayQ := hNdecay Pbad hQ_decay_ge
    have hquadQ := hNquad Pbad hQ_quad_ge
    have hpolyQ : (((Pbad : ℝ) + 1) ^ 2) ≤ c ^ (Pbad + 1) := by
      have hnonneg : 0 ≤ ((Pbad : ℝ) + 1) ^ 2 := by positivity
      nlinarith [hquadQ]
    have hμ_bound_A0 : ∀ k : ℕ, Pbad ≤ k → k ≤ Pbad → root_scaled_log a c k ≤ A0 := by
      intro k hkP hkQ
      have hk_eq : k = Pbad := by omega
      simpa [hk_eq] using le_trans hμPbad hBseed_le_A0
    have hfirst_small := weighted_tail_case_mixed_first_estimate_at_peak d w W c a η Cexp ε Pbad
      hd hwlast hW hc hroot ha_pos ha_mono hη_pos hCexp hQd hRpeak hR_one
      (by simpa [Kexp, Bwin] using hdecayQ) hquadQ
    have hres_small := weighted_tail_case_mixed_residual_estimate_of_high_peak d w W c a η τ
      Cpoly ε A0 H Pbad Pbad Pbad hd hwlast ha_pos ha_mono hc hη_pos hητ hCpoly
      hA0_nonneg hQd le_rfl le_rfl hPbad_bad hμ_bound_A0 hRheight
      hpolyQ hKclear_big (hNres Pbad hR_res_ge')
    have hPbad_pos : 0 < Pbad := by omega
    refine ⟨Pbad, le_trans hN₀_le hNlate_P, A0, hA0_one, Pbad - 1, Pbad,
      by omega, le_rfl, ?_, hfirst_small, hres_small⟩
    intro k hk_low hk_high
    omega

@[blueprint "lem:weighted-tail-case-mixed-selection-growth-control"
  (statement := /-- Assume the weighted irrationality hypotheses for $d,\mathbf w,W,c,a,b,\eta,\tau$ and the mixed sequence case. For any positive constants $C_{\exp}$ and $C_{\mathrm{poly}}$ and any $\varepsilon>0$, there are arbitrarily large natural numbers $Q$ and some $R\ge Q$ such that every start-index $k$ with $Q+2-d\le k\le R+1-d$ satisfies $\exp(k)\le X_k$, and the two deterministic bounds
  \[
    D_{Q+1-d} C_{\exp}{(\log X_{Q+2-d})^{1+\eta}\over X_{Q+2-d}}
    \quad\hbox{and}\quad
    D_{Q+1-d} {C_{\mathrm{poly}}\over X_{R+2-d}^{(\tau-\eta)/(1+\tau)}}
  \]
  are each smaller than $\varepsilon/2$, where $D_{Q+1-d}$ is the shifted clearing factor and $X_n$ is the weighted window product beginning at the start index $n$. -/)
  (proof := /-- Fix real numbers $C_{\exp}$, $C_{\mathrm{poly}}$, and $\varepsilon$ with $0<C_{\exp}$, $0<C_{\mathrm{poly}}$, and $0<\varepsilon$. Record the local envelope supplied by \cref{lem:weighted-tail-case-mixed-local-peak-envelope} and the shifted first-bound selection supplied by \cref{lem:weighted-tail-case-mixed-first-bound-small}. By \cref{lem:weighted-tail-case-mixed-residual-bound-small}, frequently many natural numbers $Q$ admit real and natural witnesses $A,P,R$ with $1\le A$ and $P<Q\le R$, for which the translated exponential lower bound and both shifted deterministic bounds hold. For each such $Q$, discard the auxiliary witnesses $A$ and $P$ and keep the same $R$. This gives exactly the required frequently occurring witnesses $R\ge Q$, together with the exponential lower bound on $Q+2-d\le k\le R+1-d$ and the two inequalities involving $D_{Q+1-d}$, $X_{Q+2-d}$, and $X_{R+2-d}$. -/)
  (title := /-- Mixed-case selection and growth control -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_selection_growth_control (d : ℕ) (w : ℕ → ℕ) (W : ℕ)
    (c : ℝ) (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ)
    (hcase : mixed_sequence_case d w W a η τ) :
    ∀ Cexp Cpoly ε : ℝ, 0 < Cexp → 0 < Cpoly → 0 < ε →
      Filter.Frequently
        (fun Q : ℕ =>
          ∃ R : ℕ, Q ≤ R ∧
            (∀ k : ℕ, Q + 2 - d ≤ k → k ≤ R + 1 - d →
              Real.exp (k : ℝ) ≤ (weighted_window_product d w a k : ℝ)) ∧
            (denominator_clearing_factor d W a (Q + 1 - d) : ℝ) *
                (Cexp * ((Real.log (weighted_window_product d w a (Q + 2 - d) : ℝ)) ^
                  (1 + η)) / (weighted_window_product d w a (Q + 2 - d) : ℝ)) < ε / 2 ∧
            (denominator_clearing_factor d W a (Q + 1 - d) : ℝ) *
                (Cpoly /
                  ((weighted_window_product d w a (R + 2 - d) : ℝ) ^
                    polynomial_tail_exponent η τ)) < ε / 2)
        atTop := by
  intro Cexp Cpoly ε hCexp hCpoly hε
  have _ :=
    weighted_tail_case_mixed_local_peak_envelope d w W c a b η τ h hcase
  have _ :=
    weighted_tail_case_mixed_first_bound_small d w W c a b η τ h hcase Cexp ε hCexp hε
  have hfreq :=
    weighted_tail_case_mixed_residual_bound_small d w W c a b η τ h hcase Cexp Cpoly ε
      hCexp hCpoly hε
  exact hfreq.mono fun Q hQ => by
    rcases hQ with ⟨_, _, _, R, _, hQR, hwindow, hfirst, hresidual⟩
    exact ⟨R, hQR, hwindow, hfirst, hresidual⟩

@[blueprint "lem:weighted-tail-case-mixed-peak-tail-split"
  (statement := /-- Assume the weighted irrationality hypotheses and the mixed case. For every $\varepsilon>0$, there are frequently, with respect to the filter at infinity, natural numbers $Q$ for which there exists a natural number $R\ge Q$ such that
  \[
    D_{Q+1-d}\sum_{k=Q+2-d}^{R+1-d} t_k<\varepsilon/2
  \]
  and
  \[
    D_{Q+1-d}\sum_{m=0}^{\infty} t_{R+2-d+m}<\varepsilon/2,
  \]
  where $D_N$ is the denominator clearing factor and $t_k$ is the weighted reciprocal term. -/)
  (proof := /-- Let $\varepsilon>0$. Unpacking \cref{def:weighted-irrationality-hypotheses} gives positivity of the sequence $a$, monotonicity of $a$, the inequalities $0<\eta<\tau$, the numerator bound $b_n\le(n+1)^\eta$, and the polynomial lower bound for the weighted window product. Apply \cref{lem:dyadic-tail-exponential-bound} and \cref{lem:dyadic-tail-polynomial-bound} to obtain positive constants $C_{\exp}$ and $C_{\mathrm{poly}}$. Put $x_n$ equal to the weighted window product from \cref{def:weighted-window-product} and $y_n=b_n$; then $x$ is non-decreasing and positive, and $y$ is non-negative. By \cref{lem:weighted-tail-case-mixed-selection-growth-control}, frequently many $Q$ admit some $R\ge Q$ for which the translated exponential lower bound holds and the two deterministic scaled bounds with $C_{\exp}$ and $C_{\mathrm{poly}}$ are already smaller than $\varepsilon/2$. Intersecting with the eventual condition $d\le Q+1$ ensures that the shifted starts used in the dyadic estimates are at least $1$. For such $Q,R$, if $Q+2-d\le R+1-d$, applying the exponential estimate on this interval bounds the finite sum of the weighted reciprocal terms from \cref{def:weighted-reciprocal-term}; if the interval is empty, that finite sum is $0$. Multiplication by the non-negative clearing factor from \cref{def:denominator-clearing-factor} and the first deterministic bound gives the first required inequality. For the residual sum, apply the polynomial estimate to every finite prefix beginning at $R+2-d$; since all weighted reciprocal terms are non-negative, the finite-prefix bounds pass to the infinite sum. Multiplication by the same non-negative clearing factor and the second deterministic bound gives the second required inequality. -/)
  (title := /-- Mixed-case peak-tail split estimate -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_peak_tail_split (d : ℕ) (w : ℕ → ℕ) (W : ℕ)
    (c : ℝ) (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ)
    (hcase : mixed_sequence_case d w W a η τ) :
    ∀ ε : ℝ, 0 < ε →
      Filter.Frequently
        (fun Q : ℕ =>
          ∃ R : ℕ, Q ≤ R ∧
            (denominator_clearing_factor d W a (Q + 1 - d) : ℝ) *
                (∑ k ∈ Finset.Icc (Q + 2 - d) (R + 1 - d),
                  weighted_reciprocal_term d w a b k) < ε / 2 ∧
            (denominator_clearing_factor d W a (Q + 1 - d) : ℝ) *
                (∑' m : ℕ, weighted_reciprocal_term d w a b (R + 2 - d + m)) < ε / 2)
        atTop := by
  classical
  have h_all : weighted_irrationality_hypotheses d w W c a b η τ := h
  rcases h with ⟨_, _, _, _, _, _, ha_pos, _, ha_mono,
    hη_pos, hητ, hb_bound, hprod_poly, _⟩
  rcases dyadic_tail_exponential_bound η hη_pos.le with ⟨Cexp, hCexp_pos, hCexp⟩
  rcases dyadic_tail_polynomial_bound η τ hη_pos.le hητ with ⟨Cpoly, hCpoly_pos, hCpoly⟩
  let x : ℕ → ℝ := fun n => (weighted_window_product d w a n : ℝ)
  let y : ℕ → ℝ := fun n => (b n : ℝ)
  have hx_mono : Monotone x := by
    intro m n hmn
    dsimp [x, weighted_window_product]
    exact_mod_cast Finset.prod_le_prod (by
      intro j hj
      exact Nat.zero_le ((a (m + j)) ^ w j)) (by
      intro j hj
      exact Nat.pow_le_pow_left (ha_mono (Nat.add_le_add_right hmn j)) (w j))
  have hx_pos : ∀ n : ℕ, 0 < x n := by
    intro n
    dsimp [x, weighted_window_product]
    exact_mod_cast Finset.prod_pos (by
      intro j hj
      exact pow_pos (ha_pos (n + j)) (w j))
  have hy_nonneg : ∀ n : ℕ, 0 ≤ y n := by
    intro n
    dsimp [y]
    positivity
  intro ε hε
  have hsel := weighted_tail_case_mixed_selection_growth_control d w W c a b η τ
    h_all hcase Cexp Cpoly ε hCexp_pos hCpoly_pos hε
  have hlate_d : ∀ᶠ Q : ℕ in atTop, d ≤ Q + 1 := by
    filter_upwards [eventually_ge_atTop d] with Q hQ
    omega
  exact (hsel.and_eventually hlate_d).mono (fun Q hQ => by
    rcases hQ with ⟨hQsel, hQlate⟩
    rcases hQsel with ⟨R, hQR, hwindow, hfirst_small, hresidual_small⟩
    let A : ℕ := Q + 2 - d
    let B : ℕ := R + 1 - d
    let S : ℕ := R + 2 - d
    let D : ℝ := (denominator_clearing_factor d W a (Q + 1 - d) : ℝ)
    have hA_one : 1 ≤ A := by
      dsimp [A]
      omega
    have hS_one : 1 ≤ S := by
      dsimp [S]
      omega
    have hD_nonneg : 0 ≤ D := by
      dsimp [D]
      positivity
    have hhalf_pos : 0 < ε / 2 := by linarith
    have hfinite_scaled : D *
        (∑ k ∈ Finset.Icc A B, weighted_reciprocal_term d w a b k) < ε / 2 := by
      by_cases hAB : A ≤ B
      · have hfinite_le :
            (∑ k ∈ Finset.Icc A B, weighted_reciprocal_term d w a b k) ≤
              Cexp * ((Real.log (x A)) ^ (1 + η)) / x A := by
          calc
            (∑ k ∈ Finset.Icc A B, weighted_reciprocal_term d w a b k)
                = ∑ k ∈ Finset.Icc A B, y k / x k := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  simp [weighted_reciprocal_term, x, y]
            _ ≤ Cexp * ((Real.log (x A)) ^ (1 + η)) / x A := by
                  exact hCexp x y A B hA_one hAB hx_mono
                    (fun k hkA hkB => hx_pos k)
                    (fun k hkA hkB => hy_nonneg k)
                    (fun k hkA hkB => by simpa [y] using hb_bound k)
                    (fun k hkA hkB => by
                      simpa [A, B, x] using hwindow k hkA hkB)
        have hscaled_le : D *
            (∑ k ∈ Finset.Icc A B, weighted_reciprocal_term d w a b k) ≤
              D * (Cexp * ((Real.log (x A)) ^ (1 + η)) / x A) := by
          exact mul_le_mul_of_nonneg_left hfinite_le hD_nonneg
        exact lt_of_le_of_lt (by simpa [D, A, x] using hscaled_le) hfirst_small
      · have hsum_zero :
            (∑ k ∈ Finset.Icc A B, weighted_reciprocal_term d w a b k) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          exact False.elim (hAB (le_trans (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2))
        simpa [hsum_zero] using hhalf_pos
    have htail_le :
        (∑' m : ℕ, weighted_reciprocal_term d w a b (S + m)) ≤
          Cpoly / ((x S) ^ polynomial_tail_exponent η τ) := by
      refine Real.tsum_le_of_sum_range_le ?_ ?_
      · intro n
        dsimp [weighted_reciprocal_term]
        exact div_nonneg (by positivity) (le_of_lt (by simpa [x] using hx_pos (S + n)))
      · intro n
        have hfinite_le :
            ∑ i ∈ Finset.range n, weighted_reciprocal_term d w a b (S + i) ≤
              ∑ k ∈ Finset.Icc S (S + n), y k / x k := by
          calc
            ∑ i ∈ Finset.range n, weighted_reciprocal_term d w a b (S + i)
                = ∑ i ∈ Finset.range n, y (S + i) / x (S + i) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  simp [weighted_reciprocal_term, x, y]
            _ = ∑ k ∈ Finset.Ico S (S + n), y k / x k := by
                  have hsub : S + n - S = n := by omega
                  rw [Finset.sum_Ico_eq_sum_range]
                  simp [Nat.add_comm]
            _ ≤ ∑ k ∈ Finset.Icc S (S + n), y k / x k := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg
                  · intro k hk
                    simp at hk ⊢
                    omega
                  · intro k hkIcc hkNotIco
                    exact div_nonneg (hy_nonneg k) (le_of_lt (hx_pos k))
        refine le_trans hfinite_le ?_
        simpa [x] using hCpoly x y S (S + n) hS_one (by omega) hx_mono
          (fun k hkS hkSn => hx_pos k)
          (fun k hkS hkSn => hy_nonneg k)
          (fun k hkS hkSn => by simpa [y] using hb_bound k)
          (fun k hkS hkSn => by simpa [x] using hprod_poly k)
    have htail_scaled_le : D *
        (∑' m : ℕ, weighted_reciprocal_term d w a b (S + m)) ≤
          D * (Cpoly / ((x S) ^ polynomial_tail_exponent η τ)) := by
      exact mul_le_mul_of_nonneg_left htail_le hD_nonneg
    have htail_scaled : D *
        (∑' m : ℕ, weighted_reciprocal_term d w a b (S + m)) < ε / 2 := by
      exact lt_of_le_of_lt (by simpa [D, S, x] using htail_scaled_le) hresidual_small
    exact ⟨R, hQR, by simpa [D, A, B] using hfinite_scaled,
      by simpa [D, S, Nat.add_assoc] using htail_scaled⟩)

@[blueprint "lem:weighted-tail-case-mixed-reciprocal-summable"
  (statement := /-- Under the weighted irrationality hypotheses, the sequence of weighted reciprocal terms is summable. -/)
  (proof := /-- Unpack the polynomial bounds in \cref{def:weighted-irrationality-hypotheses}. With $p=1+\tau-\eta$, the inequality $\eta<\tau$ gives $p>1$. The numerator bound and the lower bound for the weighted window product in \cref{def:weighted-reciprocal-term} dominate the $n$th summand by $((n+1)^p)^{-1}$, and the latter is a summable $p$-series. The comparison test gives the desired summability. -/)
  (title := /-- Summability of weighted reciprocal terms -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed_reciprocal_summable (d : ℕ) (w : ℕ → ℕ) (W : ℕ)
    (c : ℝ) (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ) :
    Summable (fun n : ℕ => weighted_reciprocal_term d w a b n) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hη_pos, hητ, hb_bound, hprod_bound, _⟩
  let p : ℝ := 1 + τ - η
  have hp : 1 < p := by
    dsimp [p]
    linarith
  have hs0 : Summable (fun n : ℕ => ((n : ℝ) ^ p)⁻¹) :=
    (Real.summable_nat_rpow_inv).2 hp
  have hs_bound : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ p)⁻¹) := by
    have hs1 := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ p)⁻¹) 1).2 hs0
    simpa [Nat.cast_add, Nat.cast_one] using hs1
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ weighted_reciprocal_term d w a b n := by
    intro n
    dsimp [weighted_reciprocal_term]
    exact div_nonneg (by positivity) (by positivity)
  have hterm_le_bound : ∀ n : ℕ,
      weighted_reciprocal_term d w a b n ≤ (((n : ℝ) + 1) ^ p)⁻¹ := by
    intro n
    let base : ℝ := (n : ℝ) + 1
    have hbase_pos : 0 < base := by
      dsimp [base]
      positivity
    have hpow_den_pos : 0 < base ^ (1 + τ) := Real.rpow_pos_of_pos hbase_pos _
    have hb_nonneg : 0 ≤ (b n : ℝ) := by positivity
    have hstep_den :
        (b n : ℝ) / (weighted_window_product d w a n : ℝ) ≤
          (b n : ℝ) / (base ^ (1 + τ)) := by
      exact div_le_div_of_nonneg_left hb_nonneg hpow_den_pos
        (by simpa [base] using hprod_bound n)
    have hstep_num :
        (b n : ℝ) / (base ^ (1 + τ)) ≤ base ^ η / base ^ (1 + τ) := by
      exact div_le_div_of_nonneg_right (by simpa [base] using hb_bound n) hpow_den_pos.le
    have hratio_eq : base ^ η / base ^ (1 + τ) = (base ^ p)⁻¹ := by
      have hsub := Real.rpow_sub hbase_pos η (1 + τ)
      have hexp : η - (1 + τ) = -p := by
        dsimp [p]
        ring
      rw [← hsub, hexp, Real.rpow_neg hbase_pos.le]
    calc
      weighted_reciprocal_term d w a b n =
          (b n : ℝ) / (weighted_window_product d w a n : ℝ) := by
        rfl
      _ ≤ (b n : ℝ) / (base ^ (1 + τ)) := hstep_den
      _ ≤ base ^ η / base ^ (1 + τ) := hstep_num
      _ = (base ^ p)⁻¹ := hratio_eq
      _ = (((n : ℝ) + 1) ^ p)⁻¹ := by simp [base]
  exact Summable.of_nonneg_of_le hterm_nonneg hterm_le_bound hs_bound

@[blueprint "lem:weighted-tail-case-mixed"
  (statement := /-- Let $d,W\in\mathbb N$, let $w,a,b:\mathbb N\to\mathbb N$, and let $c,\eta,\tau\in\mathbb R$. Assume the weighted irrationality hypotheses for these data, and assume the mixed sequence case: the large-denominator case fails and $a_n<e^n$ for infinitely many $n$. Then the sequence
  \[
    N\longmapsto D_N\,r_N
  \]
  has zero limit inferior along $\mathbb N$, where $D_N$ is the denominator clearing factor and $r_N$ is the weighted tail after $N$. -/)
  (proof := /-- Let $\varepsilon>0$. By \cref{lem:weighted-tail-case-mixed-peak-tail-split}, there are arbitrarily large indices $Q$ for which some $R\ge Q$ makes both the scaled finite segment $D_{Q+1-d}\sum_{k=Q+2-d}^{R+1-d} b_k/\prod_{j<d}a_{k+j}^{w_j}$ and the scaled residual tail $D_{Q+1-d}\sum_{m\ge0} b_{R+2-d+m}/\prod_{j<d}a_{R+2-d+m+j}^{w_j}$ smaller than $\varepsilon/2$. The summability from \cref{lem:weighted-tail-case-mixed-reciprocal-summable} permits the tail in \cref{def:weighted-tail}, at $N=Q+1-d$, to be split at the index $R+2-d$. The finite part is bounded by the displayed finite segment, the residual part is exactly the displayed residual tail, and all summands from \cref{def:weighted-reciprocal-term} are non-negative. Adding the two half-estimates gives $D_N r_N<\varepsilon$. Since the shifted indices $N=Q+1-d$ are still arbitrarily large, this proves the condition in \cref{def:has-zero-liminf-at-top}. -/)
  (title := /-- Tail estimate in the mixed case -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed (d : ℕ) (w : ℕ → ℕ) (W : ℕ)
    (c : ℝ) (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ)
    (hcase : mixed_sequence_case d w W a η τ) :
    has_zero_liminf_at_top
      (fun N : ℕ => (denominator_clearing_factor d W a N : ℝ) * weighted_tail d w a b N) := by
  intro ε hε
  have hsummable := weighted_tail_case_mixed_reciprocal_summable d w W c a b η τ h
  have hsplit := weighted_tail_case_mixed_peak_tail_split d w W c a b η τ h hcase ε hε
  rw [Filter.frequently_atTop]
  intro N₀
  rcases hsplit.forall_exists_of_atTop (N₀ + d + 1) with
    ⟨Q, hQ_large, R, hQR, hfinite, hresidual⟩
  let N : ℕ := Q + 1 - d
  refine ⟨N, ?_, ?_⟩
  · dsimp [N]
    omega
  · let A : ℕ := Q + 2 - d
    let B : ℕ := R + 1 - d
    let S : ℕ := R + 2 - d
    let L : ℕ := R - Q
    let D : ℝ := (denominator_clearing_factor d W a N : ℝ)
    let t : ℕ → ℝ := fun n => weighted_reciprocal_term d w a b n
    have hQd : d ≤ Q + 1 := by omega
    have hN_succ : N + 1 = A := by
      dsimp [N, A]
      omega
    have hAS : A + L = S := by
      dsimp [A, L, S]
      omega
    have hD_nonneg : 0 ≤ D := by
      dsimp [D]
      positivity
    have hterm_nonneg : ∀ n : ℕ, 0 ≤ t n := by
      intro n
      dsimp [t, weighted_reciprocal_term]
      exact div_nonneg (by positivity) (by positivity)
    have hshift_summable : Summable (fun m : ℕ => t (A + m)) := by
      have hs := (summable_nat_add_iff (f := t) A).2 (by simpa [t] using hsummable)
      simpa [Nat.add_comm] using hs
    have htail_eq : weighted_tail d w a b N = ∑' m : ℕ, t (A + m) := by
      unfold weighted_tail
      apply tsum_congr
      intro m
      dsimp [t]
      congr 1
      rw [hN_succ]
    have hsplit_tail := hshift_summable.sum_add_tsum_nat_add L
    have htail_split :
        weighted_tail d w a b N =
          (∑ i ∈ Finset.range L, t (A + i)) + ∑' m : ℕ, t (A + (m + L)) := by
      rw [htail_eq]
      exact hsplit_tail.symm
    have hrange_eq :
        (∑ i ∈ Finset.range L, t (A + i)) = ∑ k ∈ Finset.Ico A S, t k := by
      have hsub : S - A = L := by
        dsimp [A, S, L]
        omega
      rw [Finset.sum_Ico_eq_sum_range]
      simp [hsub]
    have hrange_le :
        (∑ i ∈ Finset.range L, t (A + i)) ≤ ∑ k ∈ Finset.Icc A B, t k := by
      rw [hrange_eq]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_Icc]
        constructor
        · exact hk.1
        · dsimp [B, S] at hk ⊢
          omega
      · intro k hkIcc hkNotIco
        exact hterm_nonneg k
    have hresidual_eq :
        (∑' m : ℕ, t (A + (m + L))) = ∑' m : ℕ, t (S + m) := by
      apply tsum_congr
      intro m
      dsimp [t]
      congr 1
      omega
    have htail_le :
        weighted_tail d w a b N ≤
          (∑ k ∈ Finset.Icc A B, t k) + ∑' m : ℕ, t (S + m) := by
      calc
        weighted_tail d w a b N =
            (∑ i ∈ Finset.range L, t (A + i)) + ∑' m : ℕ, t (A + (m + L)) := htail_split
        _ ≤ (∑ k ∈ Finset.Icc A B, t k) + ∑' m : ℕ, t (S + m) := by
          exact add_le_add hrange_le (le_of_eq hresidual_eq)
    have hfiniteD : D * (∑ k ∈ Finset.Icc A B, t k) < ε / 2 := by
      simpa [D, N, A, B, t] using hfinite
    have hresidualD : D * (∑' m : ℕ, t (S + m)) < ε / 2 := by
      simpa [D, N, S, t] using hresidual
    have hfinal : D * weighted_tail d w a b N < ε := by
      calc
        D * weighted_tail d w a b N ≤
            D * ((∑ k ∈ Finset.Icc A B, t k) + ∑' m : ℕ, t (S + m)) := by
          exact mul_le_mul_of_nonneg_left htail_le hD_nonneg
        _ = D * (∑ k ∈ Finset.Icc A B, t k) + D * (∑' m : ℕ, t (S + m)) := by
          ring
        _ < ε := by
          linarith
    simpa [D] using hfinal

@[blueprint "lem:weighted-tail-case-eventual-exponential-sequence-shifted-last-tail-bound"
  (statement := /-- Let $d\ge1$, let $a,b:\mathbb N\to\mathbb N$, and let $\eta,C\in\mathbb R$. If $a$ is positive and non-decreasing, $b_s\le(s+1)^\eta$, and $e^k\le a_k$ for every $k\ge n+d-1$, then the shifted last-coordinate tail beginning at $n$ is summable and is bounded by the supplied dyadic exponential estimate at $n+d-1$. -/)
  (proof := /-- Rewrite each finite partial sum over $m$ as an interval sum over the original index $k\ge n+d-1$. The interval is enlarged by one non-negative endpoint, and the supplied dyadic exponential estimate applies because every index in the interval lies at least at the eventual exponential threshold $n+d-1$. Uniform finite partial-sum bounds and non-negativity give summability and the same bound for the infinite sum. -/)
  (title := /-- Shifted exponential tail bound from an eventual lower bound -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_eventual_exponential_sequence_shifted_last_tail_bound
    (d : ℕ) (a b : ℕ → ℕ) (η C : ℝ) (n : ℕ)
    (hd : 0 < d)
    (hη_nonneg : 0 ≤ η)
    (hn : 1 ≤ n + d - 1)
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (hb_bound : ∀ s : ℕ, (b s : ℝ) ≤ ((s : ℝ) + 1) ^ η)
    (hcase : ∀ k : ℕ, n + d - 1 ≤ k → Real.exp (k : ℝ) ≤ (a k : ℝ))
    (hC : ∀ (x y : ℕ → ℝ) (Q R : ℕ),
        1 ≤ Q →
        Q ≤ R →
        Monotone x →
        (∀ k : ℕ, Q ≤ k → k ≤ R → 0 < x k) →
        (∀ k : ℕ, Q ≤ k → k ≤ R → 0 ≤ y k) →
        (∀ k : ℕ, Q ≤ k → k ≤ R → y k ≤ ((k : ℝ) + 1) ^ η) →
        (∀ k : ℕ, Q ≤ k → k ≤ R → Real.exp (k : ℝ) ≤ x k) →
        ∑ k ∈ Finset.Icc Q R, y k / x k ≤
          C * ((Real.log (x Q)) ^ (1 + η)) / x Q) :
    Summable (fun m : ℕ => (b (n + m) : ℝ) / (a (n + m + d - 1) : ℝ)) ∧
      (∑' m : ℕ, (b (n + m) : ℝ) / (a (n + m + d - 1) : ℝ)) ≤
        C * ((Real.log (a (n + d - 1) : ℝ)) ^ (1 + η)) /
          (a (n + d - 1) : ℝ) := by
  let q : ℕ := n + d - 1
  let y : ℕ → ℝ := fun k => (b (k + 1 - d) : ℝ)
  have hq_def : q = n + d - 1 := rfl
  have hq_sub : ∀ m : ℕ, q + m + 1 - d = n + m := by
    intro m
    dsimp [q]
    omega
  have hq_one : 1 ≤ q := by simpa [q] using hn
  have hx_mono : Monotone (fun k : ℕ => (a k : ℝ)) := by
    intro i j hij
    simpa using (show (a i : ℝ) ≤ (a j : ℝ) by exact_mod_cast ha_mono hij)
  have hfinite : ∀ r : ℕ,
      ∑ m ∈ Finset.range r, (b (n + m) : ℝ) / (a (n + m + d - 1) : ℝ) ≤
        C * ((Real.log (a q : ℝ)) ^ (1 + η)) / (a q : ℝ) := by
    intro r
    have hrange_eq :
        ∑ m ∈ Finset.range r, (b (n + m) : ℝ) / (a (n + m + d - 1) : ℝ) =
          ∑ k ∈ Finset.Ico q (q + r), y k / (a k : ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hqr : q + r - q = r := by omega
      rw [hqr]
      apply Finset.sum_congr rfl
      intro m hm
      have hidx : q + m = n + m + d - 1 := by
        dsimp [q]
        omega
      have hsub : n + m + d - 1 + 1 - d = n + m := by omega
      simp [y, hidx, hsub]
    have hsubset : Finset.Ico q (q + r) ⊆ Finset.Icc q (q + r) := by
      intro k hk
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢
      omega
    have hnonneg_extra : ∀ k ∈ Finset.Icc q (q + r), k ∉ Finset.Ico q (q + r) →
        0 ≤ y k / (a k : ℝ) := by
      intro k hk hki
      dsimp [y]
      positivity
    have hsum_subset :
        ∑ k ∈ Finset.Ico q (q + r), y k / (a k : ℝ) ≤
          ∑ k ∈ Finset.Icc q (q + r), y k / (a k : ℝ) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset hnonneg_extra
    have hdyadic := hC (fun k : ℕ => (a k : ℝ)) y q (q + r) hq_one (Nat.le_add_right q r)
      hx_mono
      (by
        intro k hkq hkr
        simpa using (show (0 : ℝ) < (a k : ℝ) by exact_mod_cast ha_pos k))
      (by
        intro k hkq hkr
        dsimp [y]
        exact_mod_cast Nat.zero_le (b (k + 1 - d)))
      (by
        intro k hkq hkr
        dsimp [y]
        have hb := hb_bound (k + 1 - d)
        have hbase_le : ((k + 1 - d : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 1 := by
          exact_mod_cast (by omega : k + 1 - d + 1 ≤ k + 1)
        exact le_trans hb (Real.rpow_le_rpow (by positivity) hbase_le hη_nonneg))
      (by
        intro k hkq hkr
        exact hcase k (by simpa [q] using hkq))
    calc
      ∑ m ∈ Finset.range r, (b (n + m) : ℝ) / (a (n + m + d - 1) : ℝ)
          = ∑ k ∈ Finset.Ico q (q + r), y k / (a k : ℝ) := hrange_eq
      _ ≤ ∑ k ∈ Finset.Icc q (q + r), y k / (a k : ℝ) := hsum_subset
      _ ≤ C * ((Real.log ((fun k : ℕ => (a k : ℝ)) q)) ^ (1 + η)) /
            (fun k : ℕ => (a k : ℝ)) q := hdyadic
      _ = C * ((Real.log (a q : ℝ)) ^ (1 + η)) / (a q : ℝ) := rfl
  have hnonneg : ∀ m : ℕ, 0 ≤ (b (n + m) : ℝ) / (a (n + m + d - 1) : ℝ) := by
    intro m
    positivity
  have hsummable : Summable (fun m : ℕ => (b (n + m) : ℝ) /
      (a (n + m + d - 1) : ℝ)) :=
    summable_of_sum_range_le hnonneg hfinite
  exact ⟨hsummable, hsummable.tsum_le_of_sum_range_le hfinite⟩

@[blueprint "lem:weighted-tail-case-eventual-exponential-sequence-scaled-tail-bound"
  (statement := /-- Under a first-window bound $K/X_n\le A$ and exponential lower bounds $e^k\le a_k$ for all $k\ge n+d-1$, the infinite $K$-scaled weighted tail beginning at $n$ is bounded by $Aa_{n+d-1}$ times the corresponding dyadic last-coordinate tail estimate. -/)
  (proof := /-- Bound each scaled summand by \cref{lem:weighted-tail-case-exponential-sequence-scaled-term-bound}. The majorant is summable and has the stated total bound by \cref{lem:weighted-tail-case-eventual-exponential-sequence-shifted-last-tail-bound}. Termwise comparison and linearity of multiplication across infinite sums give the result. -/)
  (title := /-- Scaled tail bound from an eventual exponential lower bound -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_eventual_exponential_sequence_scaled_tail_bound
    (d : ℕ) (w a b : ℕ → ℕ) (η C : ℝ) (K n : ℕ) (A : ℝ)
    (hd : 0 < d)
    (hη_nonneg : 0 ≤ η)
    (hn : 1 ≤ n + d - 1)
    (hwlast : 1 ≤ w (d - 1))
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b)
    (ha_mono : Monotone a)
    (hb_bound : ∀ s : ℕ, (b s : ℝ) ≤ ((s : ℝ) + 1) ^ η)
    (hcase : ∀ k : ℕ, n + d - 1 ≤ k → Real.exp (k : ℝ) ≤ (a k : ℝ))
    (hA_nonneg : 0 ≤ A)
    (hfirst : (K : ℝ) / (weighted_window_product d w a n : ℝ) ≤ A)
    (hC : ∀ (x y : ℕ → ℝ) (Q R : ℕ),
        1 ≤ Q →
        Q ≤ R →
        Monotone x →
        (∀ k : ℕ, Q ≤ k → k ≤ R → 0 < x k) →
        (∀ k : ℕ, Q ≤ k → k ≤ R → 0 ≤ y k) →
        (∀ k : ℕ, Q ≤ k → k ≤ R → y k ≤ ((k : ℝ) + 1) ^ η) →
        (∀ k : ℕ, Q ≤ k → k ≤ R → Real.exp (k : ℝ) ≤ x k) →
        ∑ k ∈ Finset.Icc Q R, y k / x k ≤
          C * ((Real.log (x Q)) ^ (1 + η)) / x Q) :
    (K : ℝ) * (∑' m : ℕ, weighted_reciprocal_term d w a b (n + m)) ≤
      A * (a (n + d - 1) : ℝ) *
        (C * ((Real.log (a (n + d - 1) : ℝ)) ^ (1 + η)) /
          (a (n + d - 1) : ℝ)) := by
  let g : ℕ → ℝ := fun m => (b (n + m) : ℝ) / (a (n + m + d - 1) : ℝ)
  obtain ⟨hg_summable, hg_bound⟩ :=
    weighted_tail_case_eventual_exponential_sequence_shifted_last_tail_bound d a b η C n
      hd hη_nonneg hn ha_pos ha_mono hb_bound hcase hC
  have hlast_pos : 0 < (a (n + d - 1) : ℝ) := by
    exact_mod_cast ha_pos (n + d - 1)
  have hconst_nonneg : 0 ≤ A * (a (n + d - 1) : ℝ) := by positivity
  have hmajor_summable : Summable (fun m : ℕ => A * (a (n + d - 1) : ℝ) * g m) := by
    exact hg_summable.mul_left (A * (a (n + d - 1) : ℝ))
  have hf_nonneg : ∀ m : ℕ, 0 ≤ (K : ℝ) * weighted_reciprocal_term d w a b (n + m) := by
    intro m
    unfold weighted_reciprocal_term
    positivity
  have hpoint : ∀ m : ℕ,
      (K : ℝ) * weighted_reciprocal_term d w a b (n + m) ≤
        A * (a (n + d - 1) : ℝ) * g m := by
    intro m
    simpa [g, mul_assoc] using
      weighted_tail_case_exponential_sequence_scaled_term_bound d w a b K n m A
        hd hwlast ha_pos hb_pos ha_mono hA_nonneg hfirst
  have hf_summable : Summable (fun m : ℕ => (K : ℝ) * weighted_reciprocal_term d w a b (n + m)) := by
    exact Summable.of_nonneg_of_le hf_nonneg hpoint hmajor_summable
  have htsum_le :
      (∑' m : ℕ, (K : ℝ) * weighted_reciprocal_term d w a b (n + m)) ≤
        ∑' m : ℕ, A * (a (n + d - 1) : ℝ) * g m := by
    exact hf_summable.tsum_le_tsum hpoint hmajor_summable
  calc
    (K : ℝ) * (∑' m : ℕ, weighted_reciprocal_term d w a b (n + m))
        = ∑' m : ℕ, (K : ℝ) * weighted_reciprocal_term d w a b (n + m) := by
          rw [tsum_mul_left]
    _ ≤ ∑' m : ℕ, A * (a (n + d - 1) : ℝ) * g m := htsum_le
    _ = A * (a (n + d - 1) : ℝ) * (∑' m : ℕ, g m) := by
          rw [tsum_mul_left]
    _ ≤ A * (a (n + d - 1) : ℝ) *
        (C * ((Real.log (a (n + d - 1) : ℝ)) ^ (1 + η)) /
          (a (n + d - 1) : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hg_bound hconst_nonneg

@[blueprint "lem:weighted-tail-case-eventual-exponential-sequence"
  (statement := /-- Assume \cref{def:weighted-irrationality-hypotheses} for $d,w,W,c,a,b,\eta,\tau$. If the exponential lower bound $e^n\le a_n$ holds for all sufficiently large $n$, then the denominator-cleared weighted tail sequence satisfies \cref{def:has-zero-liminf-at-top}. -/)
  (proof := /-- Use \cref{lem:dyadic-tail-exponential-bound} to choose the exponential dyadic constant. The root-scale limsup gives arbitrarily large logarithmic heights by \cref{lem:weighted-tail-case-exponential-sequence-root-scaled-log-frequently}, and \cref{lem:weighted-tail-case-exponential-sequence-frequently-good-peaks} gives arbitrarily large peak indices. Intersect these peaks with the eventual logarithmic-loss estimate from \cref{lem:weighted-tail-case-exponential-sequence-log-loss-eventually-small}, the quadratic comparison from \cref{lem:weighted-tail-case-exponential-sequence-quadratic-square-eventually-le-exp}, and the eventual exponential lower bound. At such a peak, \cref{lem:weighted-tail-case-exponential-sequence-first-window-bound} supplies the first-window estimate, and \cref{lem:weighted-tail-case-eventual-exponential-sequence-scaled-tail-bound} bounds the whole tail. The logarithmic-loss estimate then makes the scaled tail smaller than the prescribed positive number. -/)
  (title := /-- Tail estimate in the eventual exponential case -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_eventual_exponential_sequence (d : ℕ) (w : ℕ → ℕ) (W : ℕ)
    (c : ℝ) (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ)
    (hcase : ∀ᶠ n : ℕ in atTop, Real.exp (n : ℝ) ≤ (a n : ℝ)) :
    has_zero_liminf_at_top
      (fun N : ℕ => (denominator_clearing_factor d W a N : ℝ) * weighted_tail d w a b N) := by
  rcases h with ⟨hd, hwlast, hW, hc, hroot, _, ha_pos, hb_pos, ha_mono,
    hη_pos, _, hb_bound, _, hlim⟩
  rcases dyadic_tail_exponential_bound η hη_pos.le with ⟨C, hC_pos, hC⟩
  have hμfreq : ∀ M : ℝ,
      Filter.Frequently (fun n : ℕ => M ≤ root_scaled_log a c n) atTop :=
    weighted_tail_case_exponential_sequence_root_scaled_log_frequently a c hc ha_pos hlim
  have hpeaks : Filter.Frequently
      (fun Q : ℕ => is_peak_for (root_scaled_log a c) delta_sequence Q ∧
        1 ≤ root_scaled_log a c (Q + 1)) atTop :=
    weighted_tail_case_exponential_sequence_frequently_good_peaks (root_scaled_log a c) hμfreq
  intro ε hε
  have hdecay := weighted_tail_case_exponential_sequence_log_loss_eventually_small
    η C c hη_pos.le hC_pos hc ε hε
  have hquad := weighted_tail_case_exponential_sequence_quadratic_square_eventually_le_exp c hc
  have hcaseQ : ∀ᶠ Q : ℕ in atTop,
      ∀ k : ℕ, Q + 1 ≤ k → Real.exp (k : ℝ) ≤ (a k : ℝ) := by
    rcases Filter.eventually_atTop.mp hcase with ⟨T, hT⟩
    filter_upwards [eventually_ge_atTop T] with Q hQT
    intro k hk
    exact hT k (by omega)
  have hgood : Filter.Frequently
      (fun Q : ℕ =>
        (((is_peak_for (root_scaled_log a c) delta_sequence Q ∧
            1 ≤ root_scaled_log a c (Q + 1)) ∧
          (∀ L : ℝ,
            0 ≤ L →
            ((((Q : ℝ) + 1) ^ 2 + 1) ^ 2 ≤ c ^ (Q + 1)) →
            c ^ (Q + 1) ≤ L →
            C * (L ^ (1 + η)) * Real.exp (-(L / ((((Q : ℝ) + 1) ^ 2 + 1)))) < ε)) ∧
          ((((Q : ℝ) + 1) ^ 2 + 1) ^ 2 ≤ c ^ (Q + 1))) ∧
          (∀ k : ℕ, Q + 1 ≤ k → Real.exp (k : ℝ) ≤ (a k : ℝ))) atTop := by
    exact ((hpeaks.and_eventually hdecay).and_eventually hquad).and_eventually hcaseQ
  rw [Filter.frequently_atTop]
  intro N₀
  rcases hgood.forall_exists_of_atTop (N₀ + d + 1) with ⟨Q, hQ_large, hQgood⟩
  rcases hQgood with ⟨hQgood, hcaseQ_at⟩
  rcases hQgood with ⟨hQgood, hquadQ⟩
  rcases hQgood with ⟨⟨hpeak, hμ_one⟩, hdecayQ⟩
  let N : ℕ := Q + 1 - d
  refine ⟨N, ?_, ?_⟩
  · dsimp [N]
    omega
  · let n : ℕ := Q + 2 - d
    let A : ℝ := (a (Q + 1) : ℝ) ^ (-(1 : ℝ) / ((((Q : ℝ) + 1) ^ 2) + 1))
    have hQd : d ≤ Q + 1 := by omega
    have hn_last : n + d - 1 = Q + 1 := by
      dsimp [n]
      omega
    have hN_succ : N + 1 = n := by
      dsimp [N, n]
      omega
    have hfirst :
        (denominator_clearing_factor d W a N : ℝ) /
            (weighted_window_product d w a n : ℝ) ≤ A := by
      dsimp [N, n, A]
      exact weighted_tail_case_exponential_sequence_first_window_bound d w W c a Q
        hd hQd hW hwlast hc hroot ha_pos hpeak
    have hA_nonneg : 0 ≤ A := by
      dsimp [A]
      positivity
    have hn_one : 1 ≤ n + d - 1 := by
      rw [hn_last]
      omega
    have htail_bound := weighted_tail_case_eventual_exponential_sequence_scaled_tail_bound
      d w a b η C (denominator_clearing_factor d W a N) n A
      hd hη_pos.le hn_one hwlast ha_pos hb_pos ha_mono hb_bound
      (by
        intro k hk
        exact hcaseQ_at k (by simpa [hn_last] using hk)) hA_nonneg hfirst hC
    have htail_eq : weighted_tail d w a b N =
        ∑' m : ℕ, weighted_reciprocal_term d w a b (n + m) := by
      unfold weighted_tail
      congr
      ext m
      rw [hN_succ]
    have hscaled_le :
        (denominator_clearing_factor d W a N : ℝ) * weighted_tail d w a b N ≤
          A * (a (n + d - 1) : ℝ) *
            (C * ((Real.log (a (n + d - 1) : ℝ)) ^ (1 + η)) /
              (a (n + d - 1) : ℝ)) := by
      rw [htail_eq]
      exact htail_bound
    have haQ_pos : 0 < (a (Q + 1) : ℝ) := by
      exact_mod_cast ha_pos (Q + 1)
    have haQ_ne : (a (Q + 1) : ℝ) ≠ 0 := ne_of_gt haQ_pos
    let D : ℝ := (((Q : ℝ) + 1) ^ 2 + 1)
    let L : ℝ := Real.log (a (Q + 1) : ℝ)
    have hD_pos : 0 < D := by
      dsimp [D]
      positivity
    have hA_eq : A = Real.exp (-(L / D)) := by
      dsimp [A, L, D]
      rw [Real.rpow_def_of_pos haQ_pos]
      congr 1
      field_simp [hD_pos.ne']
    have hL_nonneg : 0 ≤ L := by
      dsimp [L]
      have hone : (1 : ℝ) ≤ (a (Q + 1) : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (ha_pos (Q + 1)))
      exact Real.log_nonneg hone
    have hc_pow_pos : 0 < c ^ (Q + 1) := by
      exact pow_pos (lt_trans zero_lt_one hc) (Q + 1)
    have hL_lower : c ^ (Q + 1) ≤ L := by
      unfold root_scaled_log at hμ_one
      have hmul := (le_div_iff₀ hc_pow_pos).1 hμ_one
      simpa [L, one_mul] using hmul
    have hsmall : C * (L ^ (1 + η)) * Real.exp (-(L / D)) < ε :=
      hdecayQ L hL_nonneg (by simpa [D] using hquadQ) hL_lower
    have hrhs_lt : A * (a (n + d - 1) : ℝ) *
            (C * ((Real.log (a (n + d - 1) : ℝ)) ^ (1 + η)) /
              (a (n + d - 1) : ℝ)) < ε := by
      rw [hn_last]
      rw [hA_eq]
      field_simp [haQ_ne]
      simpa [L, D, mul_comm, mul_left_comm, mul_assoc] using hsmall
    exact lt_of_le_of_lt hscaled_le hrhs_lt

@[blueprint "lem:weighted-tail-liminf-zero"
  (statement := /-- Let $d,W\in\mathbb N$, let $w,a,b:\mathbb N\to\mathbb N$, and let $c,\eta,\tau\in\mathbb R$. If \cref{def:weighted-irrationality-hypotheses} holds for these data, then for every $\varepsilon>0$ there are arbitrarily large $N\in\mathbb N$ such that
  \[
    \bigl(\mathrm{denominator\_clearing\_factor}(d,W,a,N)\bigr)\,
    \mathrm{weighted\_tail}(d,w,a,b,N)<\varepsilon .
  \]
  Equivalently, the denominator-cleared weighted tail sequence satisfies \cref{def:has-zero-liminf-at-top}. -/)
  (proof := /-- Split first on the large-denominator alternative. In that branch apply \cref{lem:weighted-tail-case-large-denominator}. If the large-denominator alternative fails, split on the global exponential lower bound; when it holds, apply \cref{lem:weighted-tail-case-exponential-sequence}. In the remaining cases, split on whether the strict failures $a_n<e^n$ occur arbitrarily far out. In the frequent-failure branch, the negation of the large-denominator alternative and the frequent failures are exactly the mixed case, so \cref{lem:weighted-tail-case-mixed} applies. In the final branch, $e^n\le a_n$ holds eventually, and \cref{lem:weighted-tail-case-eventual-exponential-sequence} gives the required zero-liminf estimate. -/)
  (title := /-- Zero liminf for weighted tails -/)
  (latexEnv := "lemma")]
lemma weighted_tail_liminf_zero (d : ℕ) (w : ℕ → ℕ) (W : ℕ) (c : ℝ)
    (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ) :
    has_zero_liminf_at_top
      (fun N : ℕ => (denominator_clearing_factor d W a N : ℝ) * weighted_tail d w a b N) := by
  by_cases hlarge : large_denominator_case d w W a η τ
  · exact weighted_tail_case_large_denominator d w W c a b η τ h hlarge
  · by_cases hexp : exponential_sequence_case a
    · exact weighted_tail_case_exponential_sequence d w W c a b η τ h hexp
    · by_cases hfreq : Filter.Frequently (fun n : ℕ => (a n : ℝ) < Real.exp (n : ℝ)) atTop
      · exact weighted_tail_case_mixed d w W c a b η τ h ⟨hlarge, hfreq⟩
      · have hevent : ∀ᶠ n : ℕ in atTop, Real.exp (n : ℝ) ≤ (a n : ℝ) := by
          have hnot : ∀ᶠ n : ℕ in atTop, ¬ (a n : ℝ) < Real.exp (n : ℝ) := by
            simpa [Filter.Frequently] using hfreq
          filter_upwards [hnot] with n hn
          exact le_of_not_gt hn
        exact weighted_tail_case_eventual_exponential_sequence d w W c a b η τ h hevent

@[blueprint "lem:weighted-series-mahler-reduction"
  (statement := /-- Let $d,W\in\mathbb N$, let $w,a,b:\mathbb N\to\mathbb N$, and let $c,\eta,\tau\in\mathbb R$. Assume the weighted irrationality hypotheses for these data. If the real sequence
  \[
  N\longmapsto \bigl(\mathrm{denominator\_clearing\_factor}(d,W,a,N)\bigr)\,\mathrm{weighted\_tail}(d,w,a,b,N)
  \]
  falls below every positive real number arbitrarily far out, then $\mathrm{weighted\_series\_sum}(d,w,a,b)$ is irrational. -/)
  (proof := /-- Write $z_n$ for the weighted reciprocal summand of \cref{def:weighted-reciprocal-term} and $D_N$ for the clearing factor of \cref{def:denominator-clearing-factor}. The positivity clauses in \cref{def:weighted-irrationality-hypotheses} make every weighted window product positive, so all $z_n$ are positive and hence non-negative and positive arbitrarily far out. The polynomial bounds in \cref{def:weighted-irrationality-hypotheses} give
  \[
  z_n\le ((n+1)^{1+\tau-\eta})^{-1},
  \]
  and since $\eta<\tau$ this comparison with a shifted $p$-series proves summability; therefore \cref{def:weighted-series-sum} is the sum of the sequence $z_n$. For $n\le N$, the inequalities $w_j\le W$ and $n+j<N+d$ show that the weighted window denominator divides $D_N$, so each number $D_N z_n$ is an integer and therefore $D_N\sum_{n\le N}z_n$ is an integer. Summability also identifies the tail in \cref{def:weighted-tail} with $\mathrm{weighted\_series\_sum}-\sum_{n\le N}z_n$. Thus the assumed zero-liminf condition on the scaled weighted tails is exactly the scaled-tail hypothesis of \cref{lem:mahler-criterion-for-real-series}, which proves irrationality of the weighted series. -/)
  (title := /-- Mahler reduction for weighted series -/)
  (latexEnv := "lemma")]
lemma weighted_series_mahler_reduction (d : ℕ) (w : ℕ → ℕ) (W : ℕ) (c : ℝ)
    (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ)
    (htail : has_zero_liminf_at_top
      (fun N : ℕ => (denominator_clearing_factor d W a N : ℝ) * weighted_tail d w a b N)) :
    Irrational (weighted_series_sum d w a b) := by
  classical
  rcases h with ⟨hd, hwlast, hW, hc_gt, hc_root, hc_unique, ha_pos, hb_pos,
    ha_mono, heta_pos, heta_tau, hb_bound, hprod_bound, hlimsup⟩
  let z : ℕ → ℝ := weighted_reciprocal_term d w a b
  let D : ℕ → ℕ := denominator_clearing_factor d W a
  have hwindow_pos : ∀ n : ℕ, 0 < weighted_window_product d w a n := by
    intro n
    rw [weighted_window_product]
    exact Finset.prod_pos fun j hj => pow_pos (ha_pos (n + j)) (w j)
  have hz_pos_all : ∀ n : ℕ, 0 < z n := by
    intro n
    have hbpos : 0 < (b n : ℝ) := by
      exact_mod_cast hb_pos n
    have hdenpos : 0 < (weighted_window_product d w a n : ℝ) := by
      exact_mod_cast hwindow_pos n
    dsimp [z, weighted_reciprocal_term]
    exact div_pos hbpos hdenpos
  have hz_nonneg : ∀ n : ℕ, 0 ≤ z n := fun n => (hz_pos_all n).le
  have hz_pos_inf : Filter.Frequently (fun n : ℕ => 0 < z n) atTop :=
    Filter.Frequently.of_forall hz_pos_all
  have hD_pos : ∀ N : ℕ, 0 < D N := by
    intro N
    dsimp [D, denominator_clearing_factor]
    exact Finset.prod_pos fun k hk => pow_pos (ha_pos k) W
  have hsummable : Summable z := by
    let p : ℝ := 1 + τ - η
    have hp : 1 < p := by
      dsimp [p]
      linarith
    have hs0 : Summable (fun n : ℕ => ((n : ℝ) ^ p)⁻¹) :=
      (Real.summable_nat_rpow_inv).2 hp
    have hs_bound : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ p)⁻¹) := by
      have hs1 := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ p)⁻¹) 1).2 hs0
      simpa [Nat.cast_add, Nat.cast_one] using hs1
    have hz_le_bound : ∀ n : ℕ, z n ≤ (((n : ℝ) + 1) ^ p)⁻¹ := by
      intro n
      let base : ℝ := (n : ℝ) + 1
      have hbase_pos : 0 < base := by
        dsimp [base]
        positivity
      have hpow_den_pos : 0 < base ^ (1 + τ) := Real.rpow_pos_of_pos hbase_pos _
      have hb_nonneg : 0 ≤ (b n : ℝ) := by positivity
      have hstep_den :
          (b n : ℝ) / (weighted_window_product d w a n : ℝ) ≤
            (b n : ℝ) / (base ^ (1 + τ)) := by
        exact div_le_div_of_nonneg_left hb_nonneg hpow_den_pos
          (by simpa [base] using hprod_bound n)
      have hstep_num :
          (b n : ℝ) / (base ^ (1 + τ)) ≤ base ^ η / base ^ (1 + τ) := by
        exact div_le_div_of_nonneg_right (by simpa [base] using hb_bound n) hpow_den_pos.le
      have hratio_eq : base ^ η / base ^ (1 + τ) = (base ^ p)⁻¹ := by
        have hsub := Real.rpow_sub hbase_pos η (1 + τ)
        have hexp : η - (1 + τ) = -p := by
          dsimp [p]
          ring
        rw [← hsub, hexp, Real.rpow_neg hbase_pos.le]
      calc
        z n = (b n : ℝ) / (weighted_window_product d w a n : ℝ) := by
          rfl
        _ ≤ (b n : ℝ) / (base ^ (1 + τ)) := hstep_den
        _ ≤ base ^ η / base ^ (1 + τ) := hstep_num
        _ = (base ^ p)⁻¹ := hratio_eq
        _ = (((n : ℝ) + 1) ^ p)⁻¹ := by simp [base]
    exact Summable.of_nonneg_of_le hz_nonneg hz_le_bound hs_bound
  have hS : HasSum z (weighted_series_sum d w a b) := by
    simpa [weighted_series_sum, z] using hsummable.hasSum
  have hwindow_dvd_D :
      ∀ {N n : ℕ}, n ∈ Finset.range (N + 1) →
        weighted_window_product d w a n ∣ D N := by
    intro N n hn
    have hn_le : n ≤ N := by
      rw [Finset.mem_range] at hn
      omega
    have hpow_dvd :
        weighted_window_product d w a n ∣ ∏ j ∈ Finset.range d, (a (n + j)) ^ W := by
      rw [weighted_window_product]
      exact Finset.prod_dvd_prod_of_dvd
        (fun j : ℕ => (a (n + j)) ^ (w j))
        (fun j : ℕ => (a (n + j)) ^ W)
        (fun j hj => pow_dvd_pow (a (n + j)) (hW.1 j (by simpa using hj)))
    have himage_subset :
        (Finset.range d).image (fun j : ℕ => n + j) ⊆ Finset.range (N + d) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj ⊢
      omega
    have himage_prod :
        (∏ k ∈ (Finset.range d).image (fun j : ℕ => n + j), (a k) ^ W) =
          ∏ j ∈ Finset.range d, (a (n + j)) ^ W := by
      rw [Finset.prod_image]
      intro x hx y hy hxy
      exact Nat.add_left_cancel hxy
    have himage_dvd :
        (∏ j ∈ Finset.range d, (a (n + j)) ^ W) ∣ D N := by
      dsimp [D]
      rw [denominator_clearing_factor]
      rw [← himage_prod]
      exact Finset.prod_dvd_prod_of_subset
        ((Finset.range d).image (fun j : ℕ => n + j))
        (Finset.range (N + d)) (fun k : ℕ => (a k) ^ W) himage_subset
    exact dvd_trans hpow_dvd himage_dvd
  have hD_int : ∀ N : ℕ, ∃ m : ℤ,
      (D N : ℝ) * (∑ n ∈ Finset.range (N + 1), z n) = (m : ℝ) := by
    intro N
    let s := Finset.range (N + 1)
    have hterm_int : ∀ n ∈ s, ∃ m : ℤ, (D N : ℝ) * z n = (m : ℝ) := by
      intro n hn
      have hwin_dvd : weighted_window_product d w a n ∣ D N := hwindow_dvd_D hn
      rcases hwin_dvd with ⟨q, hq⟩
      refine ⟨((b n * q : ℕ) : ℤ), ?_⟩
      have hwin_pos : 0 < weighted_window_product d w a n := hwindow_pos n
      have hwin_ne : ((weighted_window_product d w a n : ℝ) ≠ 0) := by
        exact_mod_cast ne_of_gt hwin_pos
      calc
        (D N : ℝ) * z n =
            ((weighted_window_product d w a n * q : ℕ) : ℝ) *
              ((b n : ℝ) / (weighted_window_product d w a n : ℝ)) := by
          rw [hq]
          simp [z, weighted_reciprocal_term]
        _ = ((b n * q : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_mul]
          field_simp [hwin_ne]
        _ = (((b n * q : ℕ) : ℤ) : ℝ) := by norm_num
    let m : ℕ → ℤ := fun n => if hn : n ∈ s then Classical.choose (hterm_int n hn) else 0
    have hm : ∀ n (hn : n ∈ s), (D N : ℝ) * z n = (m n : ℝ) := by
      intro n hn
      dsimp [m]
      rw [dif_pos hn]
      exact Classical.choose_spec (hterm_int n hn)
    refine ⟨∑ n ∈ s, m n, ?_⟩
    calc
      (D N : ℝ) * (∑ n ∈ Finset.range (N + 1), z n) =
          (D N : ℝ) * (∑ n ∈ s, z n) := by rfl
      _ = ∑ n ∈ s, (D N : ℝ) * z n := by rw [Finset.mul_sum]
      _ = ∑ n ∈ s, (m n : ℝ) := by
        exact Finset.sum_congr rfl (fun n hn => hm n hn)
      _ = ((∑ n ∈ s, m n : ℤ) : ℝ) := by simp
  have htail_eq : ∀ N : ℕ,
      weighted_tail d w a b N =
        weighted_series_sum d w a b - ∑ n ∈ Finset.range (N + 1), z n := by
    intro N
    have hsplit := hsummable.sum_add_tsum_nat_add (N + 1)
    have htotal : (∑' n : ℕ, z n) = weighted_series_sum d w a b := by
      simp [weighted_series_sum, z]
    have htail_tsum :
        weighted_tail d w a b N = ∑' k : ℕ, z (k + (N + 1)) := by
      simp [weighted_tail, z, Nat.add_comm, Nat.add_left_comm]
    rw [htail_tsum, ← htotal]
    linarith [hsplit]
  have htail_zero_parent :
      has_zero_liminf_at_top
        (fun N : ℕ =>
          (D N : ℝ) *
            (weighted_series_sum d w a b - ∑ n ∈ Finset.range (N + 1), z n)) := by
    intro ε hε
    refine (htail ε hε).mono ?_
    intro N hN
    have heq := htail_eq N
    simpa [D, heq] using hN
  exact mahler_criterion_for_real_series z (weighted_series_sum d w a b) D
    hz_nonneg hz_pos_inf hS hD_pos hD_int htail_zero_parent

@[blueprint "thm:erdos1051-general"
  (statement := /-- Let $d,W\in\mathbb N$, let $w,a,b:\mathbb N\to\mathbb N$, and let $c,\eta,\tau\in\mathbb R$. Assume $0<d$, $w_{d-1}\ge1$, $W$ is the maximum of the weights $w_j$ for $0\le j<d$, $1<c$, and $c$ is the unique positive real root of $(x-1)\sum_{j=0}^{d-1}w_jx^j-Wx^{d-1}$. Assume also that $a_n$ and $b_n$ are positive for every $n$, that $a_n$ is non-decreasing, that $0<\eta<\tau$, that $b_n\le(n+1)^\eta$ and $\prod_{j=0}^{d-1}a_{n+j}^{w_j}\ge(n+1)^{1+\tau}$ for every $n$, and that for every real $M$ the values $a_n^{1/c^n}$ are at least $M$ for arbitrarily large $n$. Then $\sum_{n\ge0} b_n/\prod_{j=0}^{d-1}a_{n+j}^{w_j}$ is irrational. -/)
  (proof := /-- By \cref{lem:weighted-tail-liminf-zero}, the scaled tails attached to the clearing factors have limit inferior zero. The Mahler reduction in \cref{lem:weighted-series-mahler-reduction} then applies to the weighted series and proves irrationality. -/)
  (title := /-- Weighted irrationality theorem -/)
  (latexEnv := "theorem")]
theorem erdos1051_general (d : ℕ) (w : ℕ → ℕ) (W : ℕ) (c : ℝ)
    (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ) :
    Irrational (weighted_series_sum d w a b) := by
  exact weighted_series_mahler_reduction d w W c a b η τ h
    (weighted_tail_liminf_zero d w W c a b η τ h)

@[blueprint "lem:unit-weights-maximum"
  (statement := /-- For every positive length $d$, the maximum of the all-ones weights among the first $d$ indices is $1$. -/)
  (proof := /-- By \cref{def:unit-weights}, every one of the first $d$ weights is equal to $1$, so each such weight is bounded above by $1$. Since $0<d$, the index $0$ lies among the first $d$ indices, and \cref{def:unit-weights} gives that its weight is exactly $1$. These two facts are precisely the two clauses of \cref{def:is-weight-maximum}. -/)
  (title := /-- Maximum for unit weights -/)
  (latexEnv := "lemma")]
lemma unit_weights_maximum (d : ℕ) (hd : 0 < d) :
    is_weight_maximum d unit_weights 1 := by
  constructor
  · intro j hj
    simp [unit_weights]
  · exact ⟨0, hd, by simp [unit_weights]⟩

@[blueprint "lem:unit-weighted-series-eq-length-product-series"
  (statement := /-- For every natural number $d$ and every sequence $a:\mathbb N\to\mathbb N$, the weighted reciprocal series with weights $w_j=1$ for all $j$ and numerator $b_n=1$ for all $n$ is equal to the length-$d$ reciprocal product series formed from $a$. -/)
  (proof := /-- Unfold \cref{def:weighted-series-sum}, \cref{def:weighted-reciprocal-term}, \cref{def:weighted-window-product}, \cref{def:length-product-series}, \cref{def:length-product-term}, and \cref{def:unit-weights}. For each index $n$, the numerator on the weighted side is $1$, and every factor in the weighted window product is $a_{n+j}^1=a_{n+j}$. Hence the two summands are identical for every $n$, so the two infinite sums are equal. -/)
  (title := /-- Unit weights recover length products -/)
  (latexEnv := "lemma")]
lemma unit_weighted_series_eq_length_product_series (d : ℕ) (a : ℕ → ℕ) :
    weighted_series_sum d unit_weights a (fun _ => 1) = length_product_series d a := by
  simp [weighted_series_sum, weighted_reciprocal_term, weighted_window_product,
    length_product_series, length_product_term, unit_weights]

@[blueprint "lem:unit-weights-general-root-equation"
  (statement := /-- For every positive integer $d$ and real number $\psi$, if $\psi^d=\psi^{d-1}+1$, then $\psi$ satisfies the weighted root equation with all weights equal to one and maximum weight $1$. -/)
  (proof := /-- By \cref{def:unit-weights,def:weighted-root-polynomial-value}, the required value is $(\psi-1)\sum_{j=0}^{d-1}\psi^j-\psi^{d-1}$. The finite geometric-sum identity rewrites $(\psi-1)\sum_{j=0}^{d-1}\psi^j$ as $\psi^d-1$. Substituting the hypothesis $\psi^d=\psi^{d-1}+1$ leaves $(\psi^{d-1}+1)-1-\psi^{d-1}=0$. -/)
  (title := /-- Unit-weight root identity -/)
  (latexEnv := "lemma")]
lemma unit_weights_general_root_equation (d : ℕ) (ψ : ℝ)
    (hd : 0 < d)
    (hψ : ψ ^ d = ψ ^ (d - 1) + 1) :
    weighted_root_polynomial_value d unit_weights 1 ψ = 0 := by
  simp [weighted_root_polynomial_value, unit_weights, mul_geom_sum, hψ]

@[blueprint "lem:eventual-polynomial-lower-bound-from-sharp-growth"
  (statement := /-- Let $d$ be a positive natural number, let $\psi>1$, and let $a:\mathbb N\to\mathbb N$ satisfy $a_n>0$ for every $n$ and be non-decreasing. If $a_n^{1/\psi^n}\to+\infty$ as $n\to\infty$, then there exists $\tau>0$ such that, for all sufficiently large $n\in\mathbb N$, $(n+1)^{1+\tau}\le\prod_{j=0}^{d-1}a_{n+j}$. -/)
  (proof := /-- Take $\tau=1$. By \cref{def:tends-to-infinity-at-root}, eventually $\psi\le a_n^{1/\psi^n}$. Since $\psi>1$, the standard exponential-polynomial comparison gives $(n+1)^2\le\psi^n$ for all sufficiently large $n$, and also $n\le\psi^n$ eventually. Raising the eventual root lower bound to the positive exponent $\psi^n$ gives $\psi^{\psi^n}\le a_n$. The definitions \cref{def:unit-weights} and \cref{def:weighted-window-product}, together with positivity of $a$, show that the all-ones window product is at least its $j=0$ factor $a_n$. Combining these eventual inequalities gives the claimed bound. -/)
  (title := /-- Polynomial lower bound from sharp growth -/)
  (latexEnv := "lemma")]
lemma eventual_polynomial_lower_bound_from_sharp_growth (d : ℕ) (ψ : ℝ) (a : ℕ → ℕ)
    (hd : 0 < d)
    (hψ : 1 < ψ)
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (hgrowth : tends_to_infinity_at_root a ψ) :
    ∃ τ : ℝ, 0 < τ ∧
      Filter.Eventually
        (fun n : ℕ => ((n : ℝ) + 1) ^ (1 + τ) ≤
          (weighted_window_product d unit_weights a n : ℝ)) atTop := by
  refine ⟨1, by norm_num, ?_⟩
  have hψ_pos : 0 < ψ := lt_trans zero_lt_one hψ
  have hpoly_small : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 4 / ψ ^ n ≤ 1 :=
    (tendsto_pow_const_div_const_pow_of_one_lt 4 hψ).eventually_le_const zero_lt_one
  have hpoly : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) ^ 2 ≤ ψ ^ n := by
    filter_upwards [hpoly_small, eventually_ge_atTop 2] with n hn_small hn_ge
    have hden_pos : 0 < ψ ^ n := pow_pos hψ_pos n
    have hn_four_le : (n : ℝ) ^ 4 ≤ ψ ^ n := by
      rw [div_le_iff₀ hden_pos] at hn_small
      simpa using hn_small
    have hn_ge_real : (2 : ℝ) ≤ n := by exact_mod_cast hn_ge
    have hshift : ((n : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ 4 := by
      nlinarith [sq_nonneg ((n : ℝ) - 2), sq_nonneg ((n : ℝ) + 1), sq_nonneg (n : ℝ)]
    exact hshift.trans hn_four_le
  have hroot : ∀ᶠ n : ℕ in atTop, ψ ≤ ((a n : ℝ) ^ ((1 : ℝ) / (ψ ^ n))) :=
    hgrowth.eventually_ge_atTop ψ
  filter_upwards [hpoly, hroot] with n hn_poly hn_root
  have hψ_pow_pos : 0 < ψ ^ n := pow_pos hψ_pos n
  have hn_le_poly : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    nlinarith [sq_nonneg (n : ℝ), sq_nonneg ((n : ℝ) + 1)]
  have hn_le_ψ_pow : (n : ℝ) ≤ ψ ^ n := hn_le_poly.trans hn_poly
  have hψ_pow_le_double : ψ ^ n ≤ ψ ^ (ψ ^ n) := by
    calc
      ψ ^ n = ψ ^ (n : ℝ) := by simp
      _ ≤ ψ ^ (ψ ^ n) := Real.rpow_le_rpow_of_exponent_le hψ.le hn_le_ψ_pow
  have ha_nonneg : 0 ≤ (a n : ℝ) := by positivity
  have hroot_nonneg : 0 ≤ (a n : ℝ) ^ ((1 : ℝ) / (ψ ^ n)) :=
    Real.rpow_nonneg ha_nonneg _
  have hdouble_le_a : ψ ^ (ψ ^ n) ≤ (a n : ℝ) := by
    have hraised : ψ ^ (ψ ^ n) ≤ ((a n : ℝ) ^ ((1 : ℝ) / (ψ ^ n))) ^ (ψ ^ n) :=
      (Real.rpow_le_rpow_iff hψ_pos.le hroot_nonneg hψ_pow_pos).2 hn_root
    have hsimp : ((a n : ℝ) ^ ((1 : ℝ) / (ψ ^ n))) ^ (ψ ^ n) = (a n : ℝ) := by
      rw [one_div]
      exact Real.rpow_inv_rpow ha_nonneg (ne_of_gt hψ_pow_pos)
    exact hraised.trans_eq hsimp
  have hfactor_nat : a n ≤ weighted_window_product d unit_weights a n := by
    unfold weighted_window_product unit_weights
    simpa using
      (Finset.single_le_prod' (s := Finset.range d) (f := fun j : ℕ => a (n + j) ^ (1 : ℕ))
        (by
          intro j hj
          simpa using Nat.succ_le_of_lt (ha_pos (n + j)))
        (Finset.mem_range.mpr hd))
  have hfactor : (a n : ℝ) ≤ (weighted_window_product d unit_weights a n : ℝ) := by
    exact_mod_cast hfactor_nat
  have hmain : ((n : ℝ) + 1) ^ 2 ≤ (weighted_window_product d unit_weights a n : ℝ) :=
    hn_poly.trans (hψ_pow_le_double.trans (hdouble_le_a.trans hfactor))
  simpa [show (1 : ℝ) + 1 = (2 : ℝ) by norm_num] using hmain

@[blueprint "lem:finite-prefix-reduction-for-irrationality"
  (statement := /-- Let $s,t:\mathbb N\to\mathbb R$ have sums $S$ and $T$, respectively. If $s_n=t_n$ for all sufficiently large $n$, if $S-T$ is rational, and if $T$ is irrational, then $S$ is irrational. -/)
  (proof := /-- Suppose, for contradiction, that $S$ is rational, say $S=p$ for some $p\in\mathbb Q$. Choose $q\in\mathbb Q$ with $S-T=q$. Then $T=p-q$, so $T$ is rational, contradicting the hypothesis that $T$ is irrational. Hence $S$ is irrational. -/)
  (title := /-- Finite-prefix irrationality transfer -/)
  (latexEnv := "lemma")]
lemma finite_prefix_reduction_for_irrationality (s t : ℕ → ℝ) (S T : ℝ)
    (hs : HasSum s S)
    (ht : HasSum t T)
    (hst : Filter.EventuallyEq atTop s t)
    (hST : ∃ q : ℚ, S - T = q)
    (hT : Irrational T) :
    Irrational S := by
  intro hSrat
  rcases hSrat with ⟨p, hp⟩
  rcases hST with ⟨q, hq⟩
  refine hT ⟨p - q, ?_⟩
  norm_num
  linarith

@[blueprint "lem:sharp-length-product-prefix-rational"
  (statement := /-- For any natural numbers $d$ and $N$, and any positive sequence $a:\mathbb N\to\mathbb N$, the finite prefix $\sum_{n<N}1/(a_n\cdots a_{n+d-1})$ is the real value of a rational number. -/)
  (proof := /-- Each summand is the reciprocal of a positive natural number by \cref{def:length-product-term, def:positive-nat-seq}, hence is the real value of a rational number. A finite sum of such rational values is again the real value of a rational number. -/)
  (title := /-- Rationality of finite length-product prefixes -/)
  (latexEnv := "lemma")]
lemma sharp_length_product_prefix_rational (d N : ℕ) (a : ℕ → ℕ)
    (ha_pos : positive_nat_seq a) :
    ∃ q : ℚ, (q : ℝ) = ∑ n ∈ Finset.range N, length_product_term d a n := by
  classical
  refine ⟨∑ n ∈ Finset.range N,
      (((∏ j ∈ Finset.range d, a (n + j) : ℕ) : ℚ)⁻¹), ?_⟩
  simp only [Rat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro n hn
  have hprod_pos : 0 < ∏ j ∈ Finset.range d, a (n + j) := by
    exact Finset.prod_pos fun j hj => ha_pos (n + j)
  simp [length_product_term]

@[blueprint "lem:sharp-length-product-tail-transfer"
  (statement := /-- Let $d,N\in\mathbb N$ and let $a:\mathbb N\to\mathbb N$ be positive. If the shifted tail series attached to $n\mapsto a_{N+n}$ is summable and irrational, then the original length-product series is irrational. -/)
  (proof := /-- By \cref{lem:sharp-length-product-prefix-rational}, the first $N$ summands form a rational real number. The summability of the shifted tail identifies the original series with this rational prefix plus the shifted length-product series, using \cref{def:length-product-series} and \cref{def:length-product-term}. The shifted summand sequence agrees everywhere with the length-product summands of $n\mapsto a_{N+n}$, so \cref{lem:finite-prefix-reduction-for-irrationality} transfers irrationality to this tail written in the original indexing. Adding the rational prefix then preserves irrationality of the original series. -/)
  (title := /-- Irrationality transfer from a shifted length-product tail -/)
  (latexEnv := "lemma")]
lemma sharp_length_product_tail_transfer (d N : ℕ) (a : ℕ → ℕ)
    (ha_pos : positive_nat_seq a)
    (htail_summable : Summable (fun n : ℕ => length_product_term d (fun m : ℕ => a (N + m)) n))
    (htail_irr : Irrational (length_product_series d (fun m : ℕ => a (N + m)))) :
    Irrational (length_product_series d a) := by
  classical
  let u : ℕ → ℝ := length_product_term d a
  let A : ℕ → ℕ := fun m : ℕ => a (N + m)
  have htail_summable_u : Summable (fun n : ℕ => u (n + N)) := by
    dsimp [u, A] at htail_summable ⊢
    convert htail_summable using 1
    ext n
    simp [length_product_term, Nat.add_comm, Nat.add_left_comm]
  have hsummable_u : Summable u := (summable_nat_add_iff (f := u) N).1 htail_summable_u
  have hsplit := hsummable_u.sum_add_tsum_nat_add N
  rcases sharp_length_product_prefix_rational d N a ha_pos with ⟨q, hq⟩
  have htail_eq : (∑' n : ℕ, u (n + N)) = length_product_series d A := by
    dsimp [u, A, length_product_series]
    apply tsum_congr
    intro n
    simp [length_product_term, Nat.add_comm, Nat.add_left_comm]
  have htail_hasSum : HasSum (fun n : ℕ => length_product_term d A n) (length_product_series d A) := by
    simpa [length_product_series] using htail_summable.hasSum
  have hshift_hasSum : HasSum (fun n : ℕ => u (n + N)) (∑' n : ℕ, u (n + N)) :=
    htail_summable_u.hasSum
  have hshift_irr : Irrational (∑' n : ℕ, u (n + N)) := by
    refine finite_prefix_reduction_for_irrationality (fun n : ℕ => u (n + N))
      (fun n : ℕ => length_product_term d A n) (∑' n : ℕ, u (n + N))
      (length_product_series d A) hshift_hasSum htail_hasSum ?_ ?_ htail_irr
    · change ∀ᶠ n in atTop, u (n + N) = length_product_term d A n
      rw [eventually_atTop]
      refine ⟨0, ?_⟩
      intro n hn
      simp [u, A, length_product_term, Nat.add_comm, Nat.add_left_comm]
    · refine ⟨0, ?_⟩
      rw [Rat.cast_zero, sub_eq_zero]
      exact htail_eq
  have hseries_eq : length_product_series d a = (q : ℝ) + ∑' n : ℕ, u (n + N) := by
    calc
      length_product_series d a = ∑' n : ℕ, u n := by rfl
      _ = (∑ n ∈ Finset.range N, u n) + ∑' n : ℕ, u (n + N) := by
        rw [hsplit]
      _ = (q : ℝ) + ∑' n : ℕ, u (n + N) := by
        rw [← hq]
  rw [hseries_eq]
  exact hshift_irr.ratCast_add q

@[blueprint "lem:sharp-shifted-weighted-hypotheses"
  (statement := /-- Let $d$ be positive, let $\psi>1$ satisfy $\psi^d=\psi^{d-1}+1$ and be the unique positive solution of this equation, and let $a:\mathbb N\to\mathbb N$ be positive, non-decreasing, and satisfy $a_n^{1/\psi^n}\to+\infty$. If, from some index $N$ onward, the all-ones weighted window products of $a$ are bounded below by $(n+1)^{1+\tau}$ for some $\tau>0$, then the shifted sequence $n\mapsto a_{N+n}$ satisfies the weighted irrationality hypotheses with unit weights, maximum weight $1$, root $\psi$, numerator sequence identically $1$, and exponents $\eta=\tau/2$ and $\tau$. -/)
  (proof := /-- The positivity, unit-weight maximum, and unit-weight root equation are supplied by \cref{def:positive-nat-seq}, \cref{lem:unit-weights-maximum}, and \cref{lem:unit-weights-general-root-equation}. The uniqueness clause follows by expanding \cref{def:weighted-root-polynomial-value} with \cref{def:unit-weights} and the finite geometric-sum identity, reducing a unit-weight polynomial root to $x^d=x^{d-1}+1$. Positivity and monotonicity pass to the shifted sequence by the corresponding hypotheses on $a$. The numerator bound follows from $1\le(n+1)^{\tau/2}$, and the product bound follows from the assumed tail bound because $(n+1)^{1+\tau}\le(N+n+1)^{1+\tau}$. Finally, the root-scale growth hypothesis from \cref{def:tends-to-infinity-at-root} and monotonicity of $a$ imply the required infinite root-scale limsup for the shifted sequence, which is \cref{def:limsup-infinite-at-root}. -/)
  (title := /-- Weighted hypotheses for the shifted sharp tail -/)
  (latexEnv := "lemma")]
lemma sharp_shifted_weighted_hypotheses (d : ℕ) (ψ : ℝ) (a : ℕ → ℕ)
    (N : ℕ) (τ : ℝ)
    (hd : 0 < d)
    (hψ_gt : 1 < ψ)
    (hψ_eq : ψ ^ d = ψ ^ (d - 1) + 1)
    (hψ_unique : ∀ x : ℝ, 0 < x → x ^ d = x ^ (d - 1) + 1 → x = ψ)
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (hgrowth : tends_to_infinity_at_root a ψ)
    (hτ_pos : 0 < τ)
    (hpoly_tail : ∀ n : ℕ, N ≤ n →
      ((n : ℝ) + 1) ^ (1 + τ) ≤ (weighted_window_product d unit_weights a n : ℝ)) :
    weighted_irrationality_hypotheses d unit_weights 1 ψ
      (fun n : ℕ => a (N + n)) (fun _ : ℕ => 1) (τ / 2) τ := by
  refine ⟨hd, by simp [unit_weights], unit_weights_maximum d hd, hψ_gt,
    unit_weights_general_root_equation d ψ hd hψ_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx_pos hxroot
    apply hψ_unique x hx_pos
    have hxpoly : x ^ d - 1 - x ^ (d - 1) = 0 := by
      simpa [weighted_root_polynomial_value, unit_weights, mul_geom_sum] using hxroot
    linarith
  · intro n
    exact ha_pos (N + n)
  · intro n
    norm_num
  · intro n m hnm
    exact ha_mono (Nat.add_le_add_left hnm N)
  · linarith
  · linarith
  · intro n
    have hbase : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
      linarith
    have hη_nonneg : 0 ≤ τ / 2 := by linarith
    simpa using Real.one_le_rpow hbase hη_nonneg
  · intro n
    have hNle : N ≤ N + n := by omega
    have htail := hpoly_tail (N + n) hNle
    have hbase_le : (n : ℝ) + 1 ≤ ((N + n : ℕ) : ℝ) + 1 := by
      have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := by positivity
      norm_num
    have hexp_nonneg : 0 ≤ 1 + τ := by linarith
    have hpow_le : ((n : ℝ) + 1) ^ (1 + τ) ≤ (((N + n : ℕ) : ℝ) + 1) ^ (1 + τ) :=
      Real.rpow_le_rpow (by positivity) hbase_le hexp_nonneg
    have hprod_eq : weighted_window_product d unit_weights (fun m : ℕ => a (N + m)) n =
        weighted_window_product d unit_weights a (N + n) := by
      simp [weighted_window_product, Nat.add_comm, Nat.add_left_comm]
    exact hpow_le.trans (by simpa [hprod_eq] using htail)
  · intro M
    have hevent := hgrowth.eventually_ge_atTop M
    refine (hevent.mono ?_).frequently
    intro n hn
    have hle_nat : a n ≤ a (N + n) := ha_mono (by omega)
    have hle_real : (a n : ℝ) ≤ (a (N + n) : ℝ) := by exact_mod_cast hle_nat
    have hbase_nonneg : 0 ≤ (a n : ℝ) := by positivity
    have hψ_pos : 0 < ψ := lt_trans zero_lt_one hψ_gt
    have hexp_nonneg : 0 ≤ (1 : ℝ) / ψ ^ n := by positivity
    exact hn.trans (Real.rpow_le_rpow hbase_nonneg hle_real hexp_nonneg)

@[blueprint "lem:sharp-irrationality-reduction"
  (statement := /-- Let $d$ be a positive natural number, let $\psi>1$ be a real number satisfying $\psi^d=\psi^{d-1}+1$, and suppose that $\psi$ is the unique positive real solution of $x^d=x^{d-1}+1$. If $a:\mathbb N\to\mathbb N$ is positive and non-decreasing and $a_n^{1/\psi^n}\to+\infty$, then the shifted length-$d$ reciprocal product series $\sum_{n\ge0}1/(a_n a_{n+1}\cdots a_{n+d-1})$ is irrational. -/)
  (proof := /-- By \cref{lem:eventual-polynomial-lower-bound-from-sharp-growth}, choose $\tau>0$ and an index $N$ such that the all-ones weighted window lower bound holds for every index at least $N$. For the shifted sequence $A_n=a_{N+n}$, \cref{lem:sharp-shifted-weighted-hypotheses} verifies the hypotheses of \cref{thm:erdos1051-general} with $\eta=\tau/2$. Hence the shifted weighted series is irrational. The identity \cref{lem:unit-weighted-series-eq-length-product-series} rewrites this as irrationality of the shifted length-product series. The same weighted hypotheses give summability of the shifted weighted reciprocal terms by \cref{lem:weighted-tail-case-mixed-reciprocal-summable}, and the unit-weight identity identifies this summability with summability of the shifted length-product summands. Finally, \cref{lem:sharp-length-product-tail-transfer} adds back the finite rational prefix and proves irrationality of the original length-product series. -/)
  (title := /-- Reduction of the sharp irrationality theorem -/)
  (latexEnv := "lemma")]
lemma sharp_irrationality_reduction (d : ℕ) (ψ : ℝ) (a : ℕ → ℕ)
    (hd : 0 < d)
    (hψ_gt : 1 < ψ)
    (hψ_eq : ψ ^ d = ψ ^ (d - 1) + 1)
    (hψ_unique : ∀ x : ℝ, 0 < x → x ^ d = x ^ (d - 1) + 1 → x = ψ)
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (hgrowth : tends_to_infinity_at_root a ψ) :
    Irrational (length_product_series d a) := by
  rcases eventual_polynomial_lower_bound_from_sharp_growth d ψ a hd hψ_gt ha_pos ha_mono hgrowth with
    ⟨τ, hτ_pos, hτ_eventually⟩
  rcases hτ_eventually.exists_forall_of_atTop with ⟨N, hN⟩
  let A : ℕ → ℕ := fun n : ℕ => a (N + n)
  have hweighted_hyp : weighted_irrationality_hypotheses d unit_weights 1 ψ A (fun _ : ℕ => 1)
      (τ / 2) τ := by
    exact sharp_shifted_weighted_hypotheses d ψ a N τ hd hψ_gt hψ_eq hψ_unique
      ha_pos ha_mono hgrowth hτ_pos hN
  have hweighted_irr : Irrational (weighted_series_sum d unit_weights A (fun _ : ℕ => 1)) :=
    erdos1051_general d unit_weights 1 ψ A (fun _ : ℕ => 1) (τ / 2) τ hweighted_hyp
  have htail_irr : Irrational (length_product_series d A) := by
    rw [← unit_weighted_series_eq_length_product_series d A]
    exact hweighted_irr
  have hweighted_summable : Summable (fun n : ℕ => weighted_reciprocal_term d unit_weights A (fun _ : ℕ => 1) n) :=
    weighted_tail_case_mixed_reciprocal_summable d unit_weights 1 ψ A (fun _ : ℕ => 1)
      (τ / 2) τ hweighted_hyp
  have htail_summable : Summable (fun n : ℕ => length_product_term d A n) := by
    convert hweighted_summable using 1
    ext n
    simp [weighted_reciprocal_term, weighted_window_product, length_product_term, unit_weights]
  exact sharp_length_product_tail_transfer d N a ha_pos (by simpa [A] using htail_summable)
    (by simpa [A] using htail_irr)

@[blueprint "thm:erdos1051-sharp-irrational"
  (statement := /-- Let $d$ be a positive natural number, let $\psi>1$ be a real number satisfying $\psi^d=\psi^{d-1}+1$, and assume that every positive real solution $x$ of $x^d=x^{d-1}+1$ equals $\psi$. If $a:\mathbb N\to\mathbb N$ satisfies $a_n>0$ for every $n$, is non-decreasing, and has $a_n^{1/\psi^n}\to+\infty$, then $\sum_{n\ge0}1/(a_n\cdots a_{n+d-1})$ is irrational. -/)
  (proof := /-- This is exactly the specialized reduction proved in \cref{lem:sharp-irrationality-reduction}. -/)
  (title := /-- Sharp all-ones irrationality theorem -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_irrational (d : ℕ) (ψ : ℝ) (a : ℕ → ℕ)
    (hd : 0 < d)
    (hψ_gt : 1 < ψ)
    (hψ_eq : ψ ^ d = ψ ^ (d - 1) + 1)
    (hψ_unique : ∀ x : ℝ, 0 < x → x ^ d = x ^ (d - 1) + 1 → x = ψ)
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (hgrowth : tends_to_infinity_at_root a ψ) :
    Irrational (length_product_series d a) := by
  exact sharp_irrationality_reduction d ψ a hd hψ_gt hψ_eq hψ_unique ha_pos ha_mono hgrowth

@[blueprint "lem:liminf-base-two-implies-phi-growth"
  (statement := /-- If a strictly increasing positive-integer sequence satisfies $\liminf a_n^{1/2^n}>1$, then $a_n^{1/\varphi^n}\to+\infty$, where $\varphi$ is the golden ratio. -/)
  (proof := /-- Since $\varphi<2$, an eventual lower bound $a_n^{1/2^n}\ge\theta>1$ implies $a_n^{1/\varphi^n}\ge\theta^{(2/\varphi)^n}$ for all sufficiently large $n$. The right-hand side tends to $+\infty$, proving the asserted root-scale growth. -/)
  (title := /-- From base two liminf to golden-ratio growth -/)
  (latexEnv := "lemma")]
lemma liminf_base_two_implies_phi_growth (a : ℕ → ℕ)
    (ha_pos : positive_nat_seq a)
    (hstrict : StrictMono a)
    (hlim : liminf_greater_than_one_at_base a 2) :
    tends_to_infinity_at_root a Real.goldenRatio := by
  rcases hlim with ⟨θ, hθ_gt, hθ_eventually⟩
  rw [tends_to_infinity_at_root]
  have hθ_pos : 0 < θ := lt_trans zero_lt_one hθ_gt
  have hbase_gt : 1 < (2 : ℝ) / Real.goldenRatio := by
    rw [one_lt_div₀ Real.goldenRatio_pos]
    exact Real.goldenRatio_lt_two
  have hbase_pos : 0 < (2 : ℝ) / Real.goldenRatio :=
    lt_trans zero_lt_one hbase_gt
  have hscale_tendsto : Tendsto (fun n : ℕ => ((2 : ℝ) / Real.goldenRatio) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hbase_gt
  have hlog_tendsto :
      Tendsto (fun n : ℕ => Real.log θ * (((2 : ℝ) / Real.goldenRatio) ^ n)) atTop atTop :=
    hscale_tendsto.const_mul_atTop (Real.log_pos hθ_gt)
  have hθ_scale_tendsto :
      Tendsto (fun n : ℕ => θ ^ (((2 : ℝ) / Real.goldenRatio) ^ n)) atTop atTop := by
    simpa [Real.rpow_def_of_pos hθ_pos] using
      (Real.tendsto_exp_comp_atTop.mpr hlog_tendsto)
  refine tendsto_atTop_mono' atTop ?_ hθ_scale_tendsto
  filter_upwards [hθ_eventually] with n hn
  have hθ_nonneg : 0 ≤ θ := le_of_lt hθ_pos
  have ha_nonneg : 0 ≤ (a n : ℝ) := by exact_mod_cast Nat.zero_le (a n)
  have hpow_nonneg : 0 ≤ (((2 : ℝ) / Real.goldenRatio) ^ n) :=
    le_of_lt (pow_pos hbase_pos n)
  have hpow_le :
      θ ^ (((2 : ℝ) / Real.goldenRatio) ^ n) ≤
        (((a n : ℝ) ^ ((1 : ℝ) / ((2 : ℝ) ^ n))) ^
          (((2 : ℝ) / Real.goldenRatio) ^ n)) :=
    Real.rpow_le_rpow hθ_nonneg hn hpow_nonneg
  calc
    θ ^ (((2 : ℝ) / Real.goldenRatio) ^ n) ≤
        (((a n : ℝ) ^ ((1 : ℝ) / ((2 : ℝ) ^ n))) ^
          (((2 : ℝ) / Real.goldenRatio) ^ n)) := hpow_le
    _ = (a n : ℝ) ^
        (((1 : ℝ) / ((2 : ℝ) ^ n)) * (((2 : ℝ) / Real.goldenRatio) ^ n)) := by
          rw [← Real.rpow_mul ha_nonneg]
    _ = (a n : ℝ) ^ ((1 : ℝ) / (Real.goldenRatio ^ n)) := by
          congr 1
          rw [div_pow]
          field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0),
            pow_ne_zero n Real.goldenRatio_ne_zero]

@[blueprint "def:prefix-with-tail"
  (statement := /-- Given two sequences $a$ and $t$ and an index $N$, the sequence $\operatorname{prefix\_with\_tail}(a,t,N)$ agrees with $a$ through index $N$ and with $t$ after index $N$. -/)
  (title := /-- Prefix with prescribed tail -/)
  (latexEnv := "definition")]
def prefix_with_tail (a t : ℕ → ℕ) (N : ℕ) : ℕ → ℕ :=
  fun n : ℕ => if n ≤ N then a n else t n

@[blueprint "def:admissible-prefix-tail-interval"
  (statement := /-- For an admissible prefix $a_0,\ldots,a_N$, the prefix-tail interval is the closed interval whose lower endpoint is obtained by continuing with the upper sequence $\gamma$ and whose upper endpoint is obtained by continuing with the lower sequence $\beta$. -/)
  (title := /-- Prefix-tail intervals -/)
  (latexEnv := "definition")]
def admissible_prefix_tail_interval (d : ℕ) (w β γ a : ℕ → ℕ) (N : ℕ) : Set ℝ :=
  Set.Icc
    (weighted_series_sum d w (prefix_with_tail a γ N) (fun _ => 1))
    (weighted_series_sum d w (prefix_with_tail a β N) (fun _ => 1))

@[blueprint "def:admissible-adjacent-overlap-eventually"
  (statement := /-- The adjacent-overlap property says that, for every sufficiently late prefix, replacing the next admissible value $a_{N+1}$ by $a_{N+1}+1$ makes the right endpoint of the latter prefix-tail interval at least the left endpoint of the former. -/)
  (title := /-- Eventual adjacent overlap -/)
  (latexEnv := "definition")]
def admissible_adjacent_overlap_eventually (d : ℕ) (w β γ : ℕ → ℕ) : Prop :=
  ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ a : ℕ → ℕ,
    admissible_box β γ a →
    a (N + 1) < γ (N + 1) →
      weighted_series_sum d w (prefix_with_tail a γ (N + 1)) (fun _ => 1) ≤
        weighted_series_sum d w
          (prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β (N + 1))
          (fun _ => 1)

@[blueprint "def:admissible-adjacent-two-window-comparison-eventually"
  (statement := /-- The exceptional two-window comparison in the adjacent-overlap argument says that, after a sufficiently late prefix and for every admissible choice with $a_{N+1}<\gamma_{N+1}$, the two weighted summands whose windows start at $N+2-d$ and $N+3-d$ for the upper-tail continuation are bounded above by the corresponding two summands after replacing $a_{N+1}$ by $a_{N+1}+1$ and continuing with the lower tail. -/)
  (title := /-- Eventual two-window endpoint comparison -/)
  (latexEnv := "definition")]
def admissible_adjacent_two_window_comparison_eventually (d : ℕ) (w β γ : ℕ → ℕ) : Prop :=
  ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ a : ℕ → ℕ,
    admissible_box β γ a →
    a (N + 1) < γ (N + 1) →
      weighted_reciprocal_term d w (prefix_with_tail a γ (N + 1)) (fun _ => 1)
          (N + 2 - d) +
        weighted_reciprocal_term d w (prefix_with_tail a γ (N + 1)) (fun _ => 1)
          (N + 3 - d) ≤
      weighted_reciprocal_term d w
          (prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β (N + 1))
          (fun _ => 1) (N + 2 - d) +
        weighted_reciprocal_term d w
          (prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β (N + 1))
          (fun _ => 1) (N + 3 - d)

@[blueprint "def:admissible-adjacent-two-window-threshold-denominator"
  (statement := /-- The denominator in the scalar threshold for the exceptional two-window rearrangement is
  \[
    \left({a_{N+1}\over a_{N+1}+1}\right)^{w_{d-2}}
      -\left({\beta_{N+2}\over\gamma_{N+2}}\right)^{w_{d-1}}.
  \]
  Positivity of this quantity is the sign condition under which the scalar rearrangement in \cref{def:admissible-adjacent-two-window-threshold} is equivalent to the original two-window inequality without reversing the inequality. -/)
  (title := /-- Two-window scalar threshold denominator -/)
  (latexEnv := "definition")]
def admissible_adjacent_two_window_threshold_denominator (d : ℕ) (w β γ a : ℕ → ℕ)
    (N : ℕ) : ℝ :=
  ((((a (N + 1) : ℝ) / (Nat.succ (a (N + 1)) : ℝ)) ^
      (w (d - 2))) -
    (((β (N + 2) : ℝ) / (γ (N + 2) : ℝ)) ^
      (w (d - 1))))

@[blueprint "def:admissible-adjacent-two-window-threshold"
  (statement := /-- The scalar threshold which appears on the right-hand side after rearranging the two exceptional adjacent-window summands. -/)
  (title := /-- Two-window scalar threshold -/)
  (latexEnv := "definition")]
def admissible_adjacent_two_window_threshold (d : ℕ) (w β γ a : ℕ → ℕ) (N : ℕ) : ℝ :=
  ((a (N + 1) : ℝ) *
      (1 - (((a (N + 1) : ℝ) / (Nat.succ (a (N + 1)) : ℝ)) ^
        (w (d - 1)))) /
      ((((a (N + 1) : ℝ) / (Nat.succ (a (N + 1)) : ℝ)) ^
          (w (d - 2))) -
        (((β (N + 2) : ℝ) / (γ (N + 2) : ℝ)) ^
          (w (d - 1)))))

@[blueprint "def:admissible-adjacent-two-window-product"
  (statement := /-- The scalar product on the left-hand side after rearranging the two exceptional adjacent-window summands. -/)
  (title := /-- Two-window scalar product -/)
  (latexEnv := "definition")]
def admissible_adjacent_two_window_product (d : ℕ) (w β a : ℕ → ℕ) (N : ℕ) : ℝ :=
  (∏ j ∈ Finset.range (d - 1),
      (((a (N + 2 - d + j) : ℝ) /
        (a (N + 3 - d + j) : ℝ)) ^ (w j))) *
    (((a (N + 1) : ℝ) / (β (N + 2) : ℝ)) ^ (w (d - 1))) *
    (a (N + 1) : ℝ)

@[blueprint "lem:admissible-adjacent-two-window-real-rearrangement"
  (statement := /-- Let $A,B,x,y,z$ be positive real numbers and let $m,k\in\mathbb N$. If the denominator $(x/(x+1))^k-(y/z)^m$ is positive and the scalar threshold inequality
  \[
    {x(1-(x/(x+1))^m)\over (x/(x+1))^k-(y/z)^m}
      \le {A\over B}\left({x\over y}\right)^m x
  \]
  holds, then the corresponding two reciprocal terms satisfy
  \[
    {1\over A x^m}+{1\over B z^m}
      \le {1\over A(x+1)^m}+{(x/(x+1))^k\over B y^m}.
  \] -/)
  (proof := /-- Divide the scalar inequality by the positive factor $x$ and then multiply by the positive scalar denominator. After clearing the remaining positive denominators $A$, $B$, $x$, $x+1$, $y$, and $z$, the claimed reciprocal-term inequality is exactly the resulting ordered-field inequality. -/)
  (title := /-- Real two-window rearrangement algebra -/)
  (latexEnv := "lemma")]
lemma admissible_adjacent_two_window_real_rearrangement (A B x y z : ℝ) (m k : ℕ)
    (hA : 0 < A) (hB : 0 < B) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hdenpos : 0 < (x / (x + 1)) ^ k - (y / z) ^ m)
    (hden : x * (1 - (x / (x + 1)) ^ m) /
        ((x / (x + 1)) ^ k - (y / z) ^ m) ≤
      (A / B) * (x / y) ^ m * x) :
    1 / (A * x ^ m) + 1 / (B * z ^ m) ≤
      1 / (A * (x + 1) ^ m) + (x / (x + 1)) ^ k / (B * y ^ m) := by
  have hx1 : 0 < x + 1 := by linarith
  have hden' : x * (1 - (x / (x + 1)) ^ m) /
      ((x / (x + 1)) ^ k - (y / z) ^ m) ≤ x * ((A / B) * (x / y) ^ m) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hden
  have hmulx : x * (1 - (x / (x + 1)) ^ m) ≤
      (x * ((A / B) * (x / y) ^ m)) * ((x / (x + 1)) ^ k - (y / z) ^ m) :=
    (div_le_iff₀ hdenpos).mp hden'
  have hmul : 1 - (x / (x + 1)) ^ m ≤
      ((A / B) * (x / y) ^ m) * ((x / (x + 1)) ^ k - (y / z) ^ m) := by
    have hmulx' : x * (1 - (x / (x + 1)) ^ m) ≤
        x * (((A / B) * (x / y) ^ m) * ((x / (x + 1)) ^ k - (y / z) ^ m)) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmulx
    exact (mul_le_mul_iff_of_pos_left hx).mp hmulx'
  simp [div_pow] at hmul ⊢
  field_simp [hA.ne', hB.ne', hx.ne', hy.ne', hz.ne', hx1.ne'] at hmul ⊢
  ring_nf at hmul ⊢
  nlinarith

@[blueprint "lem:admissible-adjacent-two-window-rearrangement"
  (statement := /-- Let $d,N\in\mathbb N$ and let $w,\beta,\gamma,a:\mathbb N\to\mathbb N$. Assume \cref{def:construction-bounds} for $(d,w,\beta,\gamma)$, assume that $a$ satisfies \cref{def:admissible-box} for $(\beta,\gamma)$, assume $a_{N+1}<\gamma_{N+1}$ and $d\le N+2$, and assume that \cref{def:admissible-adjacent-two-window-threshold-denominator} is positive at $(d,w,\beta,\gamma,a,N)$. If the scalar threshold of \cref{def:admissible-adjacent-two-window-threshold} is at most the scalar product of \cref{def:admissible-adjacent-two-window-product} at the same data, then the sum of the two upper-tail weighted reciprocal terms with starts $N+2-d$ and $N+3-d$ is at most the corresponding sum after replacing $a_{N+1}$ by $a_{N+1}+1$ and continuing with the lower tail $\beta$. -/)
  (proof := /-- Unpack \cref{def:construction-bounds} and use \cref{def:admissible-box} to obtain positivity of every admissible coordinate of $a$ and of the endpoint values of $\beta$ and $\gamma$. The case $d=0$ contradicts \cref{def:construction-bounds}. In the case $d=1$, expanding \cref{def:weighted-reciprocal-term}, \cref{def:weighted-window-product}, \cref{def:prefix-with-tail}, \cref{def:admissible-adjacent-two-window-threshold-denominator}, \cref{def:admissible-adjacent-two-window-threshold}, and \cref{def:admissible-adjacent-two-window-product} reduces the scalar hypotheses to the real rearrangement of \cref{lem:admissible-adjacent-two-window-real-rearrangement} with $A=B=1$; the extra factor $(a_{N+1}/(a_{N+1}+1))^{w_0}$ is at most $1$, so the resulting lower-tail bound is weaker than the displayed lower-tail summand. In the case $d\ge2$, set $A$ and $B$ to be the two common prefix products in the adjacent windows, set $x=a_{N+1}$, $y=\beta_{N+2}$, $z=\gamma_{N+2}$, $m=w_{d-1}$, and $k=w_{d-2}$. The lateness hypothesis $d\le N+2$ identifies the starts as $N+2-d$ and $N+3-d$ without saturation. Expanding the same definitions shows that the first upper and lower windows have denominators $Ax^m$ and $A(x+1)^m$, while the second upper and lower windows have denominators $Bz^m$ and the denominator corresponding to $(x/(x+1))^k/(By^m)$. The scalar hypotheses instantiate \cref{lem:admissible-adjacent-two-window-real-rearrangement}, and rewriting these four product identities gives the required two-summand inequality. -/)
  (title := /-- Rearrangement of the exceptional two-window inequality -/)
  (latexEnv := "lemma")]
lemma admissible_adjacent_two_window_rearrangement (d : ℕ) (w β γ a : ℕ → ℕ) (N : ℕ)
    (h : construction_bounds d w β γ)
    (ha : admissible_box β γ a)
    (hnext : a (N + 1) < γ (N + 1))
    (hlate : d ≤ N + 2)
    (hdenpos : 0 < admissible_adjacent_two_window_threshold_denominator d w β γ a N)
    (hden : admissible_adjacent_two_window_threshold d w β γ a N ≤
      admissible_adjacent_two_window_product d w β a N) :
    weighted_reciprocal_term d w (prefix_with_tail a γ (N + 1)) (fun _ => 1)
        (N + 2 - d) +
      weighted_reciprocal_term d w (prefix_with_tail a γ (N + 1)) (fun _ => 1)
        (N + 3 - d) ≤
    weighted_reciprocal_term d w
        (prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β (N + 1))
        (fun _ => 1) (N + 2 - d) +
      weighted_reciprocal_term d w
        (prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β (N + 1))
        (fun _ => 1) (N + 3 - d) := by
  classical
  rcases h with ⟨hd, hwlast, hβpos, hγpos, hβmono, hγmono, hβγ, hsummable,
    hratio, hlimit⟩
  have ha_pos : ∀ n : ℕ, 0 < a n := by
    intro n
    exact lt_of_lt_of_le (hβpos n) ((ha n).1)
  cases d with
  | zero => omega
  | succ d =>
      cases d with
      | zero =>
          let x : ℝ := a (N + 1)
          let y : ℝ := β (N + 2)
          let z : ℝ := γ (N + 2)
          let m : ℕ := w 0
          have hx : 0 < x := by
            dsimp [x]
            exact_mod_cast ha_pos (N + 1)
          have hy : 0 < y := by
            dsimp [y]
            exact_mod_cast hβpos (N + 2)
          have hz : 0 < z := by
            dsimp [z]
            exact_mod_cast hγpos (N + 2)
          have hdenpos_core : 0 < (x / (x + 1)) ^ m - (y / z) ^ m := by
            simpa [admissible_adjacent_two_window_threshold_denominator, x, y, z, m]
              using hdenpos
          have hden_core : x * (1 - (x / (x + 1)) ^ m) /
                ((x / (x + 1)) ^ m - (y / z) ^ m) ≤
              ((1 : ℝ) / 1) * (x / y) ^ m * x := by
            simpa [admissible_adjacent_two_window_threshold,
              admissible_adjacent_two_window_product, x, y, z, m, mul_comm, mul_left_comm,
              mul_assoc] using hden
          have hcore := admissible_adjacent_two_window_real_rearrangement (1 : ℝ) (1 : ℝ)
            x y z m m (by norm_num) (by norm_num) hx hy hz hdenpos_core hden_core
          have hxratio_nonneg : 0 ≤ x / (x + 1) := by positivity
          have hxratio_le_one : x / (x + 1) ≤ 1 := by
            rw [div_le_iff₀ (by linarith : 0 < x + 1)]
            linarith
          have hxpow_le_one : (x / (x + 1)) ^ m ≤ 1 :=
            pow_le_one₀ hxratio_nonneg hxratio_le_one
          have haux_le : (x / (x + 1)) ^ m / ((1 : ℝ) * y ^ m) ≤ 1 / y ^ m := by
            have hy_nonneg : 0 ≤ y ^ m := le_of_lt (pow_pos hy m)
            have := div_le_div_of_nonneg_right hxpow_le_one hy_nonneg
            simpa using this
          have hfinal : 1 / ((1 : ℝ) * x ^ m) + 1 / ((1 : ℝ) * z ^ m) ≤
              1 / ((1 : ℝ) * (x + 1) ^ m) + 1 / y ^ m :=
            hcore.trans (add_le_add_right haux_le _)
          simpa [weighted_reciprocal_term, weighted_window_product, prefix_with_tail,
            Function.update, x, y, z, m] using hfinal
      | succ d =>
          have hdN : d ≤ N := by omega
          let A : ℝ := ∏ j ∈ Finset.range (d + 1), ((a (N - d + j) : ℝ) ^ w j)
          let B : ℝ := ∏ j ∈ Finset.range (d + 1), ((a (N + 1 - d + j) : ℝ) ^ w j)
          let x : ℝ := a (N + 1)
          let y : ℝ := β (N + 2)
          let z : ℝ := γ (N + 2)
          let m : ℕ := w (d + 1)
          let k : ℕ := w d
          have hApos : 0 < A := by
            dsimp [A]
            refine Finset.prod_pos ?_
            intro j hj
            exact pow_pos (by exact_mod_cast ha_pos (N - d + j)) (w j)
          have hBpos : 0 < B := by
            dsimp [B]
            refine Finset.prod_pos ?_
            intro j hj
            exact pow_pos (by exact_mod_cast ha_pos (N + 1 - d + j)) (w j)
          have hx : 0 < x := by
            dsimp [x]
            exact_mod_cast ha_pos (N + 1)
          have hy : 0 < y := by
            dsimp [y]
            exact_mod_cast hβpos (N + 2)
          have hz : 0 < z := by
            dsimp [z]
            exact_mod_cast hγpos (N + 2)
          have hdenpos_core : 0 < (x / (x + 1)) ^ k - (y / z) ^ m := by
            simpa [admissible_adjacent_two_window_threshold_denominator, x, y, z, m, k]
              using hdenpos
          have hden_core : x * (1 - (x / (x + 1)) ^ m) /
                ((x / (x + 1)) ^ k - (y / z) ^ m) ≤
              (A / B) * (x / y) ^ m * x := by
            simpa [admissible_adjacent_two_window_threshold,
              admissible_adjacent_two_window_product, A, B, x, y, z, m, k,
              Finset.prod_div_distrib, div_pow, mul_comm, mul_left_comm, mul_assoc]
              using hden
          have hcore := admissible_adjacent_two_window_real_rearrangement A B x y z m k
            hApos hBpos hx hy hz hdenpos_core hden_core
          have hstart₀ : N + 2 - (d + 1 + 1) = N - d := by omega
          have hstart₁ : N + 3 - (d + 1 + 1) = N + 1 - d := by omega
          have hprodU₀ :
              (∏ j ∈ Finset.range (d + 1 + 1),
                  ((prefix_with_tail a γ (N + 1) (N - d + j) : ℝ) ^
                    w j)) = A * x ^ m := by
            rw [Finset.prod_range_succ]
            congr 1
            · dsimp [A]
              refine Finset.prod_congr rfl ?_
              intro j hj
              have hjlt : j < d + 1 := Finset.mem_range.mp hj
              have hle : N - d + j ≤ N + 1 := by omega
              simp [prefix_with_tail, hle]
            · have hlast : N - d + (d + 1) = N + 1 := by omega
              simp [prefix_with_tail, hlast, x, m]
          have hprodU₁ :
              (∏ j ∈ Finset.range (d + 1 + 1),
                  ((prefix_with_tail a γ (N + 1) (N + 1 - d + j) : ℝ) ^
                    w j)) = B * z ^ m := by
            rw [Finset.prod_range_succ]
            congr 1
            · dsimp [B]
              refine Finset.prod_congr rfl ?_
              intro j hj
              have hjlt : j < d + 1 := Finset.mem_range.mp hj
              have hle : N + 1 - d + j ≤ N + 1 := by omega
              simp [prefix_with_tail, hle]
            · have hlast : N + 1 - d + (d + 1) = N + 2 := by omega
              have hnle : ¬N + 2 ≤ N + 1 := by omega
              simp [prefix_with_tail, hlast, hnle, z, m]
          have hprodL₀ :
              (∏ j ∈ Finset.range (d + 1 + 1),
                  ((prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β
                    (N + 1) (N - d + j) : ℝ) ^ w j)) =
                A * (x + 1) ^ m := by
            rw [Finset.prod_range_succ]
            congr 1
            · dsimp [A]
              refine Finset.prod_congr rfl ?_
              intro j hj
              have hjlt : j < d + 1 := Finset.mem_range.mp hj
              have hle : N - d + j ≤ N + 1 := by omega
              have hne : N - d + j ≠ N + 1 := by omega
              simp [prefix_with_tail, hle, Function.update_of_ne hne]
            · have hlast : N - d + (d + 1) = N + 1 := by omega
              rw [hlast]
              simp [prefix_with_tail, x, m]
          have hprodL₁_raw :
              (∏ j ∈ Finset.range (d + 1 + 1),
                  ((prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β
                    (N + 1) (N + 1 - d + j) : ℝ) ^ w j)) =
                ((∏ j ∈ Finset.range d, ((a (N + 1 - d + j) : ℝ) ^ w j)) *
                    (x + 1) ^ k) * y ^ m := by
            rw [Finset.prod_range_succ]
            congr 1
            · rw [Finset.prod_range_succ]
              congr 1
              · refine Finset.prod_congr rfl ?_
                intro j hj
                have hjlt : j < d := Finset.mem_range.mp hj
                have hle : N + 1 - d + j ≤ N + 1 := by omega
                have hne : N + 1 - d + j ≠ N + 1 := by omega
                simp [prefix_with_tail, hle, Function.update_of_ne hne]
              · have hlast : N + 1 - d + d = N + 1 := by omega
                rw [hlast]
                simp [prefix_with_tail, x, k]
            · have hlast : N + 1 - d + (d + 1) = N + 2 := by omega
              have hnle : ¬N + 2 ≤ N + 1 := by omega
              simp [prefix_with_tail, hlast, hnle, y, m]
          have hBsplit : B = (∏ j ∈ Finset.range d,
                ((a (N + 1 - d + j) : ℝ) ^ w j)) * x ^ k := by
            dsimp [B]
            rw [Finset.prod_range_succ]
            have hlast : N + 1 - d + d = N + 1 := by omega
            simp [hlast, x, k]
          have hPpos : 0 < (∏ j ∈ Finset.range d,
                ((a (N + 1 - d + j) : ℝ) ^ w j)) := by
            refine Finset.prod_pos ?_
            intro j hj
            exact pow_pos (by exact_mod_cast ha_pos (N + 1 - d + j)) (w j)
          have hU₀ : weighted_reciprocal_term (d + 1 + 1) w
                (prefix_with_tail a γ (N + 1)) (fun _ => 1) (N - d) =
              1 / (A * x ^ m) := by
            simp [weighted_reciprocal_term, weighted_window_product, hprodU₀, mul_comm]
          have hU₁ : weighted_reciprocal_term (d + 1 + 1) w
                (prefix_with_tail a γ (N + 1)) (fun _ => 1) (N + 1 - d) =
              1 / (B * z ^ m) := by
            simp [weighted_reciprocal_term, weighted_window_product, hprodU₁, mul_comm]
          have hL₀ : weighted_reciprocal_term (d + 1 + 1) w
                (prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β (N + 1))
                (fun _ => 1) (N - d) =
              1 / (A * (x + 1) ^ m) := by
            simp [weighted_reciprocal_term, weighted_window_product, hprodL₀, mul_comm]
          have hL₁ : weighted_reciprocal_term (d + 1 + 1) w
                (prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β (N + 1))
                (fun _ => 1) (N + 1 - d) =
              (x / (x + 1)) ^ k / (B * y ^ m) := by
            simp [weighted_reciprocal_term, weighted_window_product, hprodL₁_raw,
              hBsplit, div_pow, mul_comm, mul_left_comm]
            field_simp [hPpos.ne', hx.ne', hy.ne', (by linarith : x + 1 ≠ 0)]
          simpa [hstart₀, hstart₁, hU₀, hU₁, hL₀, hL₁] using hcore

@[blueprint "lem:admissible-adjacent-two-window-denominator-comparison"
  (statement := /-- Assume \cref{def:construction-bounds} for $d,w,\beta,\gamma$. Then there is an index $M$ such that, for every $N\ge M$ and every sequence $a$ satisfying $\beta_n\le a_n\le\gamma_n$ for all $n$, the additional hypothesis $a_{N+1}<\gamma_{N+1}$ implies both positivity of the denominator in \cref{def:admissible-adjacent-two-window-threshold-denominator} and the assertion that the two-window scalar threshold of \cref{def:admissible-adjacent-two-window-threshold} at $(d,w,\beta,\gamma,a,N)$ is at most the two-window scalar product of \cref{def:admissible-adjacent-two-window-product} at $(d,w,\beta,a,N)$. -/)
  (proof := /-- Unpack \cref{def:construction-bounds}, \cref{def:admissible-adjacent-two-window-threshold-denominator}, \cref{def:admissible-adjacent-two-window-threshold}, and \cref{def:admissible-adjacent-two-window-product}. Put $c=2^{-w_{d-2}}$ and $K=w_{d-1}/(c/2)$. For every admissible $a$, positivity of $\beta_{N+1}$ and \cref{def:admissible-box} give $1/2\le a_{N+1}/(a_{N+1}+1)$. Since $\beta_n/\gamma_n\to0$ in \cref{def:construction-bounds} and $w_{d-1}\ge1$, eventually $(\beta_{N+2}/\gamma_{N+2})^{w_{d-1}}<c/2$, so the threshold denominator is at least $c/2$ and is positive. The elementary finite-geometric inequality $1-x^m\le m(1-x)$ for $0\le x\le1$ gives $a_{N+1}(1-(a_{N+1}/(a_{N+1}+1))^{w_{d-1}})\le w_{d-1}$, hence the scalar threshold is at most $K$. Finally, the coordinate inequalities in \cref{def:admissible-box} bound every ratio in the scalar product below by the corresponding ratio in the shifted product from \cref{def:construction-limit-condition}, after the shift $n=N+2-d$; the final factor is bounded in the same way. Because that shifted product tends to $+\infty$, it eventually dominates $K$, uniformly in $a$. The two eventual estimates give the denominator positivity and the scalar comparison. -/)
  (title := /-- Eventual denominator comparison for the exceptional windows -/)
  (latexEnv := "lemma")]
lemma admissible_adjacent_two_window_denominator_comparison (d : ℕ) (w β γ : ℕ → ℕ)
    (h : construction_bounds d w β γ) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ a : ℕ → ℕ,
      admissible_box β γ a →
      a (N + 1) < γ (N + 1) →
        0 < admissible_adjacent_two_window_threshold_denominator d w β γ a N ∧
          admissible_adjacent_two_window_threshold d w β γ a N ≤
            admissible_adjacent_two_window_product d w β a N := by
  classical
  rcases h with ⟨hd, hwlast, hβpos, hγpos, hβmono, hγmono, hβγ, hsummable,
    hratio, hlimit⟩
  have hnum_bound : ∀ (x : ℝ) (m : ℕ), 0 ≤ x →
      x * (1 - (x / (x + 1)) ^ m) ≤ (m : ℝ) := by
    intro x m hx
    let r : ℝ := x / (x + 1)
    have hx1pos : 0 < x + 1 := by linarith
    have hr_nonneg : 0 ≤ r := by
      positivity
    have hr_le_one : r ≤ 1 := by
      dsimp [r]
      rw [div_le_one hx1pos]
      linarith
    have hgeom := geom_sum_mul_of_le_one hr_le_one m
    have hsum_le : (∑ i ∈ Finset.range m, r ^ i) ≤ (m : ℝ) := by
      calc
        (∑ i ∈ Finset.range m, r ^ i) ≤ ∑ i ∈ Finset.range m, (1 : ℝ) := by
          gcongr with i hi
          exact pow_le_one₀ hr_nonneg hr_le_one
        _ = (m : ℝ) := by simp
    have hone_sub_nonneg : 0 ≤ 1 - r := sub_nonneg.mpr hr_le_one
    have hone_sub_pow_le : 1 - r ^ m ≤ (m : ℝ) * (1 - r) := by
      rw [← hgeom]
      exact mul_le_mul_of_nonneg_right hsum_le hone_sub_nonneg
    have hxmul := mul_le_mul_of_nonneg_left hone_sub_pow_le hx
    have hx_one_sub_le : x * (1 - r) ≤ 1 := by
      calc
        x * (1 - r) = x / (x + 1) := by
          dsimp [r]
          field_simp [hx1pos.ne']
          ring
        _ ≤ 1 := by
          simpa [r] using hr_le_one
    calc
      x * (1 - r ^ m) ≤ x * ((m : ℝ) * (1 - r)) := hxmul
      _ = (m : ℝ) * (x * (1 - r)) := by ring
      _ ≤ (m : ℝ) * 1 := by
        exact mul_le_mul_of_nonneg_left hx_one_sub_le (by positivity)
      _ = (m : ℝ) := by ring
  let c : ℝ := ((1 : ℝ) / 2) ^ (w (d - 2))
  let K : ℝ := (w (d - 1) : ℝ) / (c / 2)
  have hcpos : 0 < c := by
    dsimp [c]
    positivity
  have hc2pos : 0 < c / 2 := by positivity
  have hratio_shift : Tendsto (fun N : ℕ => (β (N + 2) : ℝ) / (γ (N + 2) : ℝ))
      atTop (𝓝 0) := by
    simpa using hratio.comp (tendsto_add_atTop_nat 2)
  have hpow_tend : Tendsto
      (fun N : ℕ => ((β (N + 2) : ℝ) / (γ (N + 2) : ℝ)) ^ (w (d - 1)))
      atTop (𝓝 0) := by
    have hpow := hratio_shift.pow (w (d - 1))
    have hwne : w (d - 1) ≠ 0 := by omega
    simpa [hwne] using hpow
  have hsmall_ratio : ∀ᶠ N : ℕ in atTop,
      ((β (N + 2) : ℝ) / (γ (N + 2) : ℝ)) ^ (w (d - 1)) < c / 2 :=
    hpow_tend.eventually_lt_const hc2pos
  let L : ℕ → ℝ := fun n : ℕ =>
    (∏ j ∈ Finset.range (d - 1),
      (((β (n + j) : ℝ) / (γ (n + j + 1) : ℝ)) ^ (w j))) *
    (((β (n + d - 1) : ℝ) / (β (n + d) : ℝ)) ^ (w (d - 1))) *
    (β (n + d - 1) : ℝ)
  have hL_tend : Tendsto L atTop atTop := by
    simpa [L, construction_limit_condition] using hlimit
  have hshift : Tendsto (fun N : ℕ => N + 2 - d) atTop atTop := by
    simpa using (Filter.tendsto_sub_atTop_nat d).comp (tendsto_add_atTop_nat 2)
  have hlarge_product : ∀ᶠ N : ℕ in atTop, K ≤ L (N + 2 - d) :=
    (hL_tend.comp hshift).eventually_ge_atTop K
  refine Filter.eventually_atTop.1 ?_
  filter_upwards [hsmall_ratio, hlarge_product, eventually_ge_atTop d] with N hsmall hlarge hNd a ha hnext
  have haNp1_pos_nat : 0 < a (N + 1) := lt_of_lt_of_le (hβpos (N + 1)) (ha (N + 1)).1
  have haNp1_pos : 0 < (a (N + 1) : ℝ) := by exact_mod_cast haNp1_pos_nat
  have hhalf_le : ((1 : ℝ) / 2) ≤ (a (N + 1) : ℝ) / (Nat.succ (a (N + 1)) : ℝ) := by
    have haNp1_one_le : (1 : ℝ) ≤ (a (N + 1) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt haNp1_pos_nat
    rw [Nat.cast_succ]
    field_simp [show (a (N + 1) : ℝ) + 1 ≠ 0 by positivity]
    nlinarith
  have hfirst_ge : c ≤
      (((a (N + 1) : ℝ) / (Nat.succ (a (N + 1)) : ℝ)) ^ (w (d - 2))) := by
    dsimp [c]
    exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2) hhalf_le (w (d - 2))
  have hden_lower : c / 2 < admissible_adjacent_two_window_threshold_denominator d w β γ a N := by
    unfold admissible_adjacent_two_window_threshold_denominator
    nlinarith
  have hdenpos : 0 < admissible_adjacent_two_window_threshold_denominator d w β γ a N :=
    lt_trans hc2pos hden_lower
  have hthreshold_le_K : admissible_adjacent_two_window_threshold d w β γ a N ≤ K := by
    have hnum_le :
        (a (N + 1) : ℝ) *
            (1 - ((a (N + 1) : ℝ) / (Nat.succ (a (N + 1)) : ℝ)) ^ (w (d - 1))) ≤
          (w (d - 1) : ℝ) := by
      simpa [Nat.cast_succ] using
        hnum_bound (a (N + 1) : ℝ) (w (d - 1)) (le_of_lt haNp1_pos)
    have hden_ge_raw : c / 2 ≤
        ((((a (N + 1) : ℝ) / (Nat.succ (a (N + 1)) : ℝ)) ^ (w (d - 2))) -
          (((β (N + 2) : ℝ) / (γ (N + 2) : ℝ)) ^ (w (d - 1)))) := by
      simpa [admissible_adjacent_two_window_threshold_denominator] using le_of_lt hden_lower
    have hden_nonneg_raw : 0 ≤
        ((((a (N + 1) : ℝ) / (Nat.succ (a (N + 1)) : ℝ)) ^ (w (d - 2))) -
          (((β (N + 2) : ℝ) / (γ (N + 2) : ℝ)) ^ (w (d - 1)))) :=
      le_trans (le_of_lt hc2pos) hden_ge_raw
    unfold admissible_adjacent_two_window_threshold
    calc
      (a (N + 1) : ℝ) *
            (1 - ((a (N + 1) : ℝ) / (Nat.succ (a (N + 1)) : ℝ)) ^ (w (d - 1))) /
          ((((a (N + 1) : ℝ) / (Nat.succ (a (N + 1)) : ℝ)) ^ (w (d - 2))) -
            (((β (N + 2) : ℝ) / (γ (N + 2) : ℝ)) ^ (w (d - 1)))) ≤
          (w (d - 1) : ℝ) /
            ((((a (N + 1) : ℝ) / (Nat.succ (a (N + 1)) : ℝ)) ^ (w (d - 2))) -
              (((β (N + 2) : ℝ) / (γ (N + 2) : ℝ)) ^ (w (d - 1)))) := by
        exact div_le_div_of_nonneg_right hnum_le hden_nonneg_raw
      _ ≤ (w (d - 1) : ℝ) / (c / 2) := by
        exact div_le_div_of_nonneg_left (by positivity) hc2pos hden_ge_raw
      _ = K := rfl
  have hL_le_product : L (N + 2 - d) ≤ admissible_adjacent_two_window_product d w β a N := by
    have hβ_le_a_real : ∀ i : ℕ, (β i : ℝ) ≤ (a i : ℝ) := by
      intro i
      exact_mod_cast (ha i).1
    have ha_le_γ_real : ∀ i : ℕ, (a i : ℝ) ≤ (γ i : ℝ) := by
      intro i
      exact_mod_cast (ha i).2
    have hβ_nonneg_real : ∀ i : ℕ, 0 ≤ (β i : ℝ) := by
      intro i
      positivity
    have ha_nonneg_real : ∀ i : ℕ, 0 ≤ (a i : ℝ) := by
      intro i
      positivity
    have hβ_pos_real : ∀ i : ℕ, 0 < (β i : ℝ) := by
      intro i
      exact_mod_cast hβpos i
    have hγ_pos_real : ∀ i : ℕ, 0 < (γ i : ℝ) := by
      intro i
      exact_mod_cast hγpos i
    have ha_pos_real : ∀ i : ℕ, 0 < (a i : ℝ) := by
      intro i
      exact_mod_cast lt_of_lt_of_le (hβpos i) (ha i).1
    have hratio_le : ∀ i k : ℕ,
        (β i : ℝ) / (γ k : ℝ) ≤ (a i : ℝ) / (a k : ℝ) := by
      intro i k
      calc
        (β i : ℝ) / (γ k : ℝ) ≤ (a i : ℝ) / (γ k : ℝ) := by
          exact div_le_div_of_nonneg_right (hβ_le_a_real i) (le_of_lt (hγ_pos_real k))
        _ ≤ (a i : ℝ) / (a k : ℝ) := by
          exact div_le_div_of_nonneg_left (ha_nonneg_real i) (ha_pos_real k) (ha_le_γ_real k)
    have hidx_succ : ∀ j : ℕ, N + 2 - d + j + 1 = N + 3 - d + j := by
      intro j
      omega
    have hidx_last₁ : N + 2 - d + d - 1 = N + 1 := by omega
    have hidx_last₂ : N + 2 - d + d = N + 2 := by omega
    have hprod_le :
        (∏ j ∈ Finset.range (d - 1),
          (((β (N + 2 - d + j) : ℝ) / (γ (N + 2 - d + j + 1) : ℝ)) ^ (w j))) ≤
        (∏ j ∈ Finset.range (d - 1),
          (((a (N + 2 - d + j) : ℝ) / (a (N + 3 - d + j) : ℝ)) ^ (w j))) := by
      refine Finset.prod_le_prod ?_ ?_
      · intro j hj
        positivity
      · intro j hj
        have hbase := hratio_le (N + 2 - d + j) (N + 3 - d + j)
        have hbase' :
            (β (N + 2 - d + j) : ℝ) / (γ (N + 2 - d + j + 1) : ℝ) ≤
              (a (N + 2 - d + j) : ℝ) / (a (N + 3 - d + j) : ℝ) := by
          simpa [hidx_succ j] using hbase
        exact pow_le_pow_left₀ (by positivity) hbase' (w j)
    have hprod_nonneg : 0 ≤
        (∏ j ∈ Finset.range (d - 1),
          (((a (N + 2 - d + j) : ℝ) / (a (N + 3 - d + j) : ℝ)) ^ (w j))) := by
      exact Finset.prod_nonneg (by intro j hj; positivity)
    have hlastpow_le :
        (((β (N + 1) : ℝ) / (β (N + 2) : ℝ)) ^ (w (d - 1))) ≤
          (((a (N + 1) : ℝ) / (β (N + 2) : ℝ)) ^ (w (d - 1))) := by
      have hbase : (β (N + 1) : ℝ) / (β (N + 2) : ℝ) ≤
          (a (N + 1) : ℝ) / (β (N + 2) : ℝ) := by
        exact div_le_div_of_nonneg_right (hβ_le_a_real (N + 1)) (hβ_nonneg_real (N + 2))
      exact pow_le_pow_left₀ (by positivity) hbase (w (d - 1))
    have hlastpow_lower_nonneg : 0 ≤
        (((β (N + 1) : ℝ) / (β (N + 2) : ℝ)) ^ (w (d - 1))) := by
      positivity
    have hlastpow_upper_nonneg : 0 ≤
        (((a (N + 1) : ℝ) / (β (N + 2) : ℝ)) ^ (w (d - 1))) := by
      positivity
    dsimp [L, admissible_adjacent_two_window_product]
    simp_rw [hidx_last₁, hidx_last₂]
    calc
      (∏ j ∈ Finset.range (d - 1),
          (((β (N + 2 - d + j) : ℝ) / (γ (N + 2 - d + j + 1) : ℝ)) ^ (w j))) *
            (((β (N + 1) : ℝ) / (β (N + 2) : ℝ)) ^ (w (d - 1))) *
          (β (N + 1) : ℝ) ≤
        (∏ j ∈ Finset.range (d - 1),
          (((a (N + 2 - d + j) : ℝ) / (a (N + 3 - d + j) : ℝ)) ^ (w j))) *
            (((β (N + 1) : ℝ) / (β (N + 2) : ℝ)) ^ (w (d - 1))) *
          (β (N + 1) : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hprod_le hlastpow_lower_nonneg)
            (hβ_nonneg_real (N + 1))
      _ ≤ (∏ j ∈ Finset.range (d - 1),
          (((a (N + 2 - d + j) : ℝ) / (a (N + 3 - d + j) : ℝ)) ^ (w j))) *
            (((a (N + 1) : ℝ) / (β (N + 2) : ℝ)) ^ (w (d - 1))) *
          (β (N + 1) : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlastpow_le hprod_nonneg)
            (hβ_nonneg_real (N + 1))
      _ ≤ (∏ j ∈ Finset.range (d - 1),
          (((a (N + 2 - d + j) : ℝ) / (a (N + 3 - d + j) : ℝ)) ^ (w j))) *
            (((a (N + 1) : ℝ) / (β (N + 2) : ℝ)) ^ (w (d - 1))) *
          (a (N + 1) : ℝ) := by
          exact mul_le_mul_of_nonneg_left (hβ_le_a_real (N + 1))
            (mul_nonneg hprod_nonneg hlastpow_upper_nonneg)
  exact ⟨hdenpos, hthreshold_le_K.trans (hlarge.trans hL_le_product)⟩

@[blueprint "lem:admissible-adjacent-two-window-comparison"
  (statement := /-- Let $d\in\mathbb N$ and let $w,\beta,\gamma:\mathbb N\to\mathbb N$ satisfy \cref{def:construction-bounds}. Then there exists $M\in\mathbb N$ such that, for every $N\ge M$ and every $a:\mathbb N\to\mathbb N$ satisfying \cref{def:admissible-box} for $(\beta,\gamma)$ with $a_{N+1}<\gamma_{N+1}$, the sum of the two weighted reciprocal terms with constant numerator $1$ for the upper-tail continuation $\operatorname{prefix\_with\_tail}(a,\gamma,N+1)$ and starting indices $N+2-d$ and $N+3-d$ is at most the corresponding sum for $\operatorname{prefix\_with\_tail}(a[N+1\mapsto a_{N+1}+1],\beta,N+1)$. -/)
  (proof := /-- Choose the threshold supplied by \cref{lem:admissible-adjacent-two-window-denominator-comparison} and enlarge it, if necessary, so that every $N$ beyond the threshold also satisfies $d\le N+2$. For such an $N$, every admissible prefix $a$, and every admissible value $a_{N+1}<\gamma_{N+1}$, the denominator-comparison lemma gives both the positivity of the scalar threshold denominator and the scalar denominator comparison obtained after clearing the two exceptional windows. Applying \cref{lem:admissible-adjacent-two-window-rearrangement} with this lateness condition and these two scalar hypotheses converts the scalar inequality back into the desired comparison of the two weighted reciprocal summands. This is exactly the assertion of \cref{def:admissible-adjacent-two-window-comparison-eventually}. -/)
  (title := /-- Two-window comparison from the construction limit -/)
  (latexEnv := "lemma")]
lemma admissible_adjacent_two_window_comparison (d : ℕ) (w β γ : ℕ → ℕ)
    (h : construction_bounds d w β γ) :
    admissible_adjacent_two_window_comparison_eventually d w β γ := by
  rcases admissible_adjacent_two_window_denominator_comparison d w β γ h with ⟨M, hM⟩
  refine ⟨max M d, ?_⟩
  intro N hN a ha hnext
  have hM_le : M ≤ N := le_trans (Nat.le_max_left M d) hN
  have hlate : d ≤ N + 2 := by
    have hd_le_N : d ≤ N := le_trans (Nat.le_max_right M d) hN
    omega
  rcases hM N hM_le a ha hnext with ⟨hdenpos, hden⟩
  exact admissible_adjacent_two_window_rearrangement d w β γ a N h ha hnext hlate hdenpos hden

@[blueprint "lem:admissible-adjacent-two-exception-tsum-le"
  (statement := /-- Let $f,g:\mathbb N\to\mathbb R$ be non-negative sequences, and assume that $g$ is summable. If $f_n\le g_n$ away from two distinct indices $e_0,e_1$, and if $f_{e_0}+f_{e_1}\le g_{e_0}+g_{e_1}$, then $\sum_n f_n\le\sum_n g_n$. -/)
  (proof := /-- For each finite partial sum of $f$, split the range into the terms outside $\{e_0,e_1\}$ and the terms inside $\{e_0,e_1\}$. The outside part is bounded term by term by the corresponding partial sum of $g$, while the inside part is bounded by the two exceptional $g$-terms. The resulting finite $g$-sum is bounded by the infinite sum of $g$, since $g$ is non-negative and summable. Passing to the infinite sum of $f$ uses the standard non-negative real-series bound. -/)
  (title := /-- Infinite-sum comparison with two exceptions -/)
  (latexEnv := "lemma")]
lemma admissible_adjacent_two_exception_tsum_le (f g : ℕ → ℝ) (e0 e1 : ℕ)
    (hne : e0 ≠ e1)
    (hf_nonneg : ∀ n : ℕ, 0 ≤ f n)
    (hg_nonneg : ∀ n : ℕ, 0 ≤ g n)
    (hg : Summable g)
    (hother : ∀ n : ℕ, n ≠ e0 → n ≠ e1 → f n ≤ g n)
    (hex : f e0 + f e1 ≤ g e0 + g e1) :
    (∑' n : ℕ, f n) ≤ ∑' n : ℕ, g n := by
  classical
  refine Real.tsum_le_of_sum_range_le hf_nonneg ?_
  intro r
  let s : Finset ℕ := Finset.range r
  let E : Finset ℕ := {e0, e1}
  let C : Finset ℕ := s.filter (fun n : ℕ => n ≠ e0 ∧ n ≠ e1)
  let B : Finset ℕ := s.filter (fun n : ℕ => ¬ (n ≠ e0 ∧ n ≠ e1))
  have hsplit : (∑ n ∈ s, f n) = (∑ n ∈ C, f n) + ∑ n ∈ B, f n := by
    have h := Finset.sum_filter_add_sum_filter_not s
      (fun n : ℕ => n ≠ e0 ∧ n ≠ e1) f
    simpa [C, B, add_comm] using h.symm
  have hC_le : (∑ n ∈ C, f n) ≤ ∑ n ∈ C, g n := by
    refine Finset.sum_le_sum ?_
    intro n hn
    have hn' : n ≠ e0 ∧ n ≠ e1 := by
      exact (Finset.mem_filter.mp hn).2
    exact hother n hn'.1 hn'.2
  have hB_subset : B ⊆ E := by
    intro n hn
    have hn' : ¬ (n ≠ e0 ∧ n ≠ e1) := (Finset.mem_filter.mp hn).2
    by_cases h0 : n = e0
    · simp [E, h0]
    · have h1 : n = e1 := by
        by_contra h1
        exact hn' ⟨h0, h1⟩
      simp [E, h1]
  have hB_le_E : (∑ n ∈ B, f n) ≤ ∑ n ∈ E, f n := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hB_subset (by
      intro n hnE hnB
      exact hf_nonneg n)
  have hE_f : (∑ n ∈ E, f n) = f e0 + f e1 := by
    simp [E, hne]
  have hB_le : (∑ n ∈ B, f n) ≤ f e0 + f e1 := hB_le_E.trans_eq hE_f
  have hdisj : Disjoint C E := by
    rw [Finset.disjoint_left]
    intro n hnC hnE
    have hn' : n ≠ e0 ∧ n ≠ e1 := (Finset.mem_filter.mp hnC).2
    simp [E] at hnE
    rcases hnE with rfl | rfl
    · exact hn'.1 rfl
    · exact hn'.2 rfl
  have hE_g : (∑ n ∈ E, g n) = g e0 + g e1 := by
    simp [E, hne]
  have hsum_union : (∑ n ∈ C ∪ E, g n) = (∑ n ∈ C, g n) + ∑ n ∈ E, g n := by
    exact Finset.sum_union hdisj
  have hCg_le : (∑ n ∈ C, g n) + (g e0 + g e1) ≤ ∑' n : ℕ, g n := by
    rw [← hE_g, ← hsum_union]
    exact hg.sum_le_tsum (C ∪ E) (by
      intro n hn
      exact hg_nonneg n)
  calc
    (∑ n ∈ s, f n) = (∑ n ∈ C, f n) + ∑ n ∈ B, f n := hsplit
    _ ≤ (∑ n ∈ C, g n) + (f e0 + f e1) := add_le_add hC_le hB_le
    _ ≤ (∑ n ∈ C, g n) + (g e0 + g e1) := add_le_add_right hex _
    _ ≤ ∑' n : ℕ, g n := hCg_le

@[blueprint "lem:admissible-adjacent-intervals-overlap"
  (statement := /-- Let $d\in\mathbb N$ and let $w,\beta,\gamma:\mathbb N\to\mathbb N$ satisfy \cref{def:construction-bounds}. Then there exists $M\in\mathbb N$ such that, for every $N\ge M$ and every sequence $a:\mathbb N\to\mathbb N$ satisfying $\beta_n\le a_n\le\gamma_n$ for all $n$, if $a_{N+1}<\gamma_{N+1}$, then the prefix-tail endpoint with prefix $a$ and upper tail $\gamma$ through $N+1$ is at most the prefix-tail endpoint with $a_{N+1}$ replaced by $a_{N+1}+1$ and lower tail $\beta$ through $N+1$. Equivalently, the inequality in \cref{def:admissible-adjacent-overlap-eventually} holds for all sufficiently large $N$. -/)
  (proof := /-- Let $M$ be the maximum of the threshold from \cref{lem:admissible-adjacent-two-window-comparison}, the index $d$, and a threshold after which $(\beta_m/\gamma_m)^{w_{d-1}}\le 2^{-W}$, where $W=\sum_{j<d}w_j$; the latter threshold exists by the ratio limit in \cref{def:construction-bounds}. Fix $N\ge M$, an admissible sequence $a$, and $a_{N+1}<\gamma_{N+1}$. Let $f_n$ be the upper-tail summand and $g_n$ the lower-tail summand after replacing $a_{N+1}$ by $a_{N+1}+1$. The summands are non-negative, and $g$ is summable because its denominator sequence is pointwise bounded below by the lower endpoint sequence $\beta$, whose reciprocal window series is summable in \cref{def:construction-bounds}. For $n<N+2-d$, the window has not reached $N+1$, so $f_n=g_n$. For $n>N+3-d$, if the window lies wholly after $N+1$, the pointwise bound $\beta\le\gamma$ gives $f_n\le g_n$; if it still crosses $N+1$, split the denominator product at the changed coordinate and at the last coordinate of the window. The estimate $a_{N+1}+1\le2a_{N+1}$ and the bound $w_r\le W$ control the changed factor by $2^W$, while the small-ratio threshold and $w_{d-1}\ge1$ make the last lower-tail factor smaller by at least $2^{-W}$, so again $f_n\le g_n$. The two remaining starts $N+2-d$ and $N+3-d$ are bounded as a pair by \cref{lem:admissible-adjacent-two-window-comparison}. Applying \cref{lem:admissible-adjacent-two-exception-tsum-le} to these pointwise comparisons gives the desired inequality of the two endpoint series, which is exactly \cref{def:admissible-adjacent-overlap-eventually}. -/)
  (title := /-- Adjacent interval overlap -/)
  (latexEnv := "lemma")]
lemma admissible_adjacent_intervals_overlap (d : ℕ) (w β γ : ℕ → ℕ)
    (h : construction_bounds d w β γ) :
    admissible_adjacent_overlap_eventually d w β γ := by
  classical
  rcases admissible_adjacent_two_window_comparison d w β γ h with ⟨Mtwo, hMtwo⟩
  rcases h with ⟨hd_pos, hwlast, hβpos, hγpos, hβmono, hγmono, hβγ, hβsummable,
    hratio, hlimit⟩
  let W : ℕ := ∑ j ∈ Finset.range d, w j
  have hpow_tend : Tendsto (fun n : ℕ => ((β n : ℝ) / (γ n : ℝ)) ^ (w (d - 1)))
      atTop (𝓝 0) := by
    have hpow := hratio.pow (w (d - 1))
    have hwne : w (d - 1) ≠ 0 := by omega
    simpa [hwne] using hpow
  have hhalfW_pos : 0 < ((1 : ℝ) / 2) ^ W := by positivity
  have hsmall_eventually : ∀ᶠ n : ℕ in atTop,
      ((β n : ℝ) / (γ n : ℝ)) ^ (w (d - 1)) ≤ ((1 : ℝ) / 2) ^ W :=
    (hpow_tend.eventually_lt_const hhalfW_pos).mono (fun n hn => le_of_lt hn)
  rcases Filter.eventually_atTop.1 hsmall_eventually with ⟨Msmall, hMsmall⟩
  refine ⟨max (max Mtwo d) Msmall, ?_⟩
  intro N hN a ha hnext
  let f : ℕ → ℝ := fun n : ℕ =>
    weighted_reciprocal_term d w (prefix_with_tail a γ (N + 1)) (fun _ => 1) n
  let g : ℕ → ℝ := fun n : ℕ =>
    weighted_reciprocal_term d w
      (prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β (N + 1))
      (fun _ => 1) n
  have hmax_le : max Mtwo d ≤ N := le_trans (Nat.le_max_left (max Mtwo d) Msmall) hN
  have hMtwo_le : Mtwo ≤ N := le_trans (Nat.le_max_left Mtwo d) hmax_le
  have hdN : d ≤ N := le_trans (Nat.le_max_right Mtwo d) hmax_le
  have hMsmall_le : Msmall ≤ N := le_trans (Nat.le_max_right (max Mtwo d) Msmall) hN
  have hne : N + 2 - d ≠ N + 3 - d := by omega
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    dsimp [f, weighted_reciprocal_term]
    positivity
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := by
    intro n
    dsimp [g, weighted_reciprocal_term]
    positivity
  have hg_sum : Summable g := by
    have hlower : ∀ i : ℕ,
        β i ≤ prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β (N + 1) i := by
      intro i
      by_cases hi : i ≤ N + 1
      · by_cases hik : i = N + 1
        · subst i
          simp [prefix_with_tail]
          exact le_trans (ha (N + 1)).1 (Nat.le_succ (a (N + 1)))
        · simp [prefix_with_tail, hi, Function.update_of_ne hik, (ha i).1]
      · simp [prefix_with_tail, hi]
    have hle_beta : ∀ n : ℕ,
        g n ≤ (1 : ℝ) / (weighted_window_product d w β n : ℝ) := by
      intro n
      have hprod_nat : weighted_window_product d w β n ≤
          weighted_window_product d w
            (prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β (N + 1)) n := by
        unfold weighted_window_product
        refine Finset.prod_le_prod ?_ ?_
        · intro j hj
          exact Nat.zero_le _
        · intro j hj
          exact Nat.pow_le_pow_left (hlower (n + j)) (w j)
      have hprod_pos : 0 < (weighted_window_product d w β n : ℝ) := by
        have hprod_pos_nat : 0 < weighted_window_product d w β n := by
          unfold weighted_window_product
          refine Finset.prod_pos ?_
          intro j hj
          exact pow_pos (hβpos (n + j)) (w j)
        exact_mod_cast hprod_pos_nat
      have hprod_le : (weighted_window_product d w β n : ℝ) ≤
          (weighted_window_product d w
            (prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β (N + 1)) n : ℝ) := by
        exact_mod_cast hprod_nat
      dsimp [g, weighted_reciprocal_term]
      simpa using one_div_le_one_div_of_le hprod_pos hprod_le
    exact Summable.of_nonneg_of_le hg_nonneg hle_beta hβsummable
  have hother : ∀ n : ℕ, n ≠ N + 2 - d → n ≠ N + 3 - d → f n ≤ g n := by
    have hterm_before : ∀ n : ℕ, n < N + 2 - d → f n = g n := by
      intro n hn
      have hseq : ∀ j ∈ Finset.range d,
          prefix_with_tail a γ (N + 1) (n + j) =
            prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β (N + 1)
              (n + j) := by
        intro j hj
        have hjlt : j < d := Finset.mem_range.mp hj
        have hleK : n + j ≤ N + 1 := by omega
        have hneK : n + j ≠ N + 1 := by omega
        simp [prefix_with_tail, hleK, Function.update_of_ne hneK]
      have hprod_eq : weighted_window_product d w (prefix_with_tail a γ (N + 1)) n =
          weighted_window_product d w
            (prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β (N + 1)) n := by
        unfold weighted_window_product
        refine Finset.prod_congr rfl ?_
        intro j hj
        rw [hseq j hj]
      dsimp [f, g, weighted_reciprocal_term]
      rw [hprod_eq]
    have hterm_after : ∀ n : ℕ, N + 3 - d < n → f n ≤ g n := by
      intro n hafter
      by_cases htail : N + 1 < n
      · have hprod_nat : weighted_window_product d w
            (prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β (N + 1)) n ≤
          weighted_window_product d w (prefix_with_tail a γ (N + 1)) n := by
          unfold weighted_window_product
          refine Finset.prod_le_prod ?_ ?_
          · intro j hj
            exact Nat.zero_le _
          · intro j hj
            have hnle : ¬ n + j ≤ N + 1 := by omega
            simp [prefix_with_tail, hnle]
            exact Nat.pow_le_pow_left (hβγ (n + j)) (w j)
        have hprod_pos : 0 < (weighted_window_product d w
            (prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β (N + 1)) n : ℝ) := by
          have hprod_pos_nat : 0 < weighted_window_product d w
              (prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β (N + 1)) n := by
            unfold weighted_window_product
            refine Finset.prod_pos ?_
            intro j hj
            have hnle : ¬ n + j ≤ N + 1 := by omega
            simp [prefix_with_tail, hnle]
            exact pow_pos (hβpos (n + j)) (w j)
          exact_mod_cast hprod_pos_nat
        have hprod_le : (weighted_window_product d w
            (prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β (N + 1)) n : ℝ) ≤
          (weighted_window_product d w (prefix_with_tail a γ (N + 1)) n : ℝ) := by
          exact_mod_cast hprod_nat
        dsimp [f, g, weighted_reciprocal_term]
        simpa using one_div_le_one_div_of_le hprod_pos hprod_le
      · have hn_le : n ≤ N + 1 := le_of_not_gt htail
        let K : ℕ := N + 1
        let r : ℕ := K - n
        let lastJ : ℕ := d - 1
        let S : Finset ℕ := Finset.range d
        let Rseq : ℕ → ℕ :=
          prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β (N + 1)
        let Lseq : ℕ → ℕ := prefix_with_tail a γ (N + 1)
        let Rfac : ℕ → ℝ := fun j : ℕ => (Rseq (n + j) : ℝ) ^ (w j)
        let Lfac : ℕ → ℝ := fun j : ℕ => (Lseq (n + j) : ℝ) ^ (w j)
        let T : Finset ℕ := (S.erase r).erase lastJ
        have hnr : n + r = K := by
          dsimp [r, K]
          omega
        have hr_mem : r ∈ S := by
          dsimp [S, r, K]
          rw [Finset.mem_range]
          omega
        have hlast_mem : lastJ ∈ S := by
          dsimp [S, lastJ]
          rw [Finset.mem_range]
          omega
        have hr_ne_last : r ≠ lastJ := by
          dsimp [r, lastJ, K]
          omega
        have hlast_mem_erase : lastJ ∈ S.erase r := by
          exact Finset.mem_erase.mpr ⟨Ne.symm hr_ne_last, hlast_mem⟩
        have hwr_le_W : w r ≤ W := by
          dsimp [W]
          exact Finset.single_le_sum (fun j hj => Nat.zero_le _) hr_mem
        have hlast_ge_M : Msmall ≤ n + lastJ := by
          dsimp [lastJ]
          omega
        have hsmall_last : ((β (n + lastJ) : ℝ) / (γ (n + lastJ) : ℝ)) ^ (w (d - 1)) ≤
            ((1 : ℝ) / 2) ^ W := hMsmall (n + lastJ) hlast_ge_M
        have hrest_le' : (∏ j ∈ T, Rfac j) ≤ ∏ j ∈ T, Lfac j := by
          refine Finset.prod_le_prod ?_ ?_
          · intro j hj
            positivity
          · intro j hj
            have hj_in_erase : j ∈ S.erase r := (Finset.mem_erase.mp hj).2
            have hj_not_r : j ≠ r := (Finset.mem_erase.mp hj_in_erase).1
            by_cases hjle : n + j ≤ K
            · have hneK : n + j ≠ K := by
                intro heq
                have hjr : j = r := by
                  dsimp [r]
                  omega
                exact hj_not_r hjr
              simp [Rfac, Lfac, Rseq, Lseq, prefix_with_tail, K, hjle,
                Function.update_of_ne hneK]
            · have hbase : (β (n + j) : ℝ) ≤ (γ (n + j) : ℝ) := by
                exact_mod_cast hβγ (n + j)
              simp [Rfac, Lfac, Rseq, Lseq, prefix_with_tail, K, hjle]
              exact pow_le_pow_left₀ (by positivity) hbase (w j)
        have haK_pos_nat : 0 < a (N + 1) := lt_of_lt_of_le (hβpos (N + 1)) (ha (N + 1)).1
        have hsucc_le_two_nat : a (N + 1) + 1 ≤ 2 * a (N + 1) := by omega
        have hsucc_le_two : ((a (N + 1) + 1 : ℕ) : ℝ) ≤ 2 * (a (N + 1) : ℝ) := by
          exact_mod_cast hsucc_le_two_nat
        have hRr_eq : Rfac r = (((a (N + 1) + 1 : ℕ) : ℝ) ^ (w r)) := by
          have hle : n + r ≤ N + 1 := by dsimp [K] at hnr; omega
          have heq : n + r = N + 1 := by dsimp [K] at hnr; omega
          dsimp [Rfac, Rseq]
          rw [heq]
          simp [prefix_with_tail]
        have hLr_eq : Lfac r = ((a (N + 1) : ℝ) ^ (w r)) := by
          have hle : n + r ≤ N + 1 := by dsimp [K] at hnr; omega
          have heq : n + r = N + 1 := by dsimp [K] at hnr; omega
          dsimp [Lfac, Lseq]
          rw [heq]
          simp [prefix_with_tail]
        have htwo_pow_le : (2 : ℝ) ^ (w r) ≤ (2 : ℝ) ^ W := by
          exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hwr_le_W
        have hRr_le : Rfac r ≤ (2 : ℝ) ^ W * Lfac r := by
          calc
            Rfac r = (((a (N + 1) + 1 : ℕ) : ℝ) ^ (w r)) := hRr_eq
            _ ≤ (2 * (a (N + 1) : ℝ)) ^ (w r) :=
                pow_le_pow_left₀ (by positivity) hsucc_le_two (w r)
            _ = (2 : ℝ) ^ (w r) * (a (N + 1) : ℝ) ^ (w r) := by rw [mul_pow]
            _ ≤ (2 : ℝ) ^ W * (a (N + 1) : ℝ) ^ (w r) := by
                exact mul_le_mul_of_nonneg_right htwo_pow_le (by positivity)
            _ = (2 : ℝ) ^ W * Lfac r := by rw [hLr_eq]
        have hlast_tail : ¬ n + lastJ ≤ N + 1 := by
          dsimp [lastJ]
          omega
        have hRlast_eq : Rfac lastJ = ((β (n + lastJ) : ℝ) ^ (w (d - 1))) := by
          simp [Rfac, Rseq, prefix_with_tail, lastJ, hlast_tail]
        have hLlast_eq : Lfac lastJ = ((γ (n + lastJ) : ℝ) ^ (w (d - 1))) := by
          simp [Lfac, Lseq, prefix_with_tail, lastJ, hlast_tail]
        have hγlast_pos : 0 < (γ (n + lastJ) : ℝ) := by
          exact_mod_cast hγpos (n + lastJ)
        have hγpow_pos : 0 < (γ (n + lastJ) : ℝ) ^ (w (d - 1)) :=
          pow_pos hγlast_pos (w (d - 1))
        have hRlast_le : Rfac lastJ ≤ ((1 : ℝ) / 2) ^ W * Lfac lastJ := by
          have hsmall' : (β (n + lastJ) : ℝ) ^ (w (d - 1)) /
                (γ (n + lastJ) : ℝ) ^ (w (d - 1)) ≤ ((1 : ℝ) / 2) ^ W := by
            simpa [div_pow] using hsmall_last
          rw [div_le_iff₀ hγpow_pos] at hsmall'
          calc
            Rfac lastJ = (β (n + lastJ) : ℝ) ^ (w (d - 1)) := hRlast_eq
            _ ≤ ((1 : ℝ) / 2) ^ W * (γ (n + lastJ) : ℝ) ^ (w (d - 1)) := hsmall'
            _ = ((1 : ℝ) / 2) ^ W * Lfac lastJ := by rw [hLlast_eq]
        have htwo_half : (2 : ℝ) ^ W * ((1 : ℝ) / 2) ^ W = 1 := by
          rw [← mul_pow]
          norm_num
        have hpair : Rfac r * Rfac lastJ ≤ Lfac r * Lfac lastJ := by
          calc
            Rfac r * Rfac lastJ ≤
                ((2 : ℝ) ^ W * Lfac r) * (((1 : ℝ) / 2) ^ W * Lfac lastJ) := by
              exact mul_le_mul hRr_le hRlast_le (by positivity) (by positivity)
            _ = Lfac r * Lfac lastJ := by
              calc
                ((2 : ℝ) ^ W * Lfac r) * (((1 : ℝ) / 2) ^ W * Lfac lastJ)
                    = ((2 : ℝ) ^ W * ((1 : ℝ) / 2) ^ W) * (Lfac r * Lfac lastJ) := by ring
                _ = Lfac r * Lfac lastJ := by rw [htwo_half]; ring
        have hsplitR : (∏ j ∈ S, Rfac j) = (∏ j ∈ T, Rfac j) * (Rfac r * Rfac lastJ) := by
          dsimp [T]
          rw [← Finset.prod_erase_mul S Rfac hr_mem]
          rw [← Finset.prod_erase_mul (S.erase r) Rfac hlast_mem_erase]
          ring
        have hsplitL : (∏ j ∈ S, Lfac j) = (∏ j ∈ T, Lfac j) * (Lfac r * Lfac lastJ) := by
          dsimp [T]
          rw [← Finset.prod_erase_mul S Lfac hr_mem]
          rw [← Finset.prod_erase_mul (S.erase r) Lfac hlast_mem_erase]
          ring
        have hprod_le_real : (∏ j ∈ S, Rfac j) ≤ ∏ j ∈ S, Lfac j := by
          rw [hsplitR, hsplitL]
          exact mul_le_mul hrest_le' hpair (by positivity) (by positivity)
        have hprod_le : (weighted_window_product d w Rseq n : ℝ) ≤
            (weighted_window_product d w Lseq n : ℝ) := by
          simpa [weighted_window_product, S, Rfac, Lfac, Rseq, Lseq] using hprod_le_real
        have hRseq_pos : ∀ i : ℕ, 0 < Rseq i := by
          intro i
          by_cases hi : i ≤ N + 1
          · by_cases hik : i = N + 1
            · subst i
              simp [Rseq, prefix_with_tail]
            · simp [Rseq, prefix_with_tail, hi, Function.update_of_ne hik]
              exact lt_of_lt_of_le (hβpos i) (ha i).1
          · simp [Rseq, prefix_with_tail, hi]
            exact hβpos i
        have hprod_pos : 0 < (weighted_window_product d w Rseq n : ℝ) := by
          have hprod_pos_nat : 0 < weighted_window_product d w Rseq n := by
            unfold weighted_window_product
            refine Finset.prod_pos ?_
            intro j hj
            exact pow_pos (hRseq_pos (n + j)) (w j)
          exact_mod_cast hprod_pos_nat
        dsimp [f, g, weighted_reciprocal_term, Rseq, Lseq]
        simpa using one_div_le_one_div_of_le hprod_pos hprod_le
    intro n hn0 hn1
    by_cases hbefore : n < N + 2 - d
    · exact le_of_eq (hterm_before n hbefore)
    · have hafter : N + 3 - d < n := by omega
      exact hterm_after n hafter
  have hex : f (N + 2 - d) + f (N + 3 - d) ≤ g (N + 2 - d) + g (N + 3 - d) := by
    simpa [f, g] using hMtwo N hMtwo_le a ha hnext
  have hle := admissible_adjacent_two_exception_tsum_le f g (N + 2 - d) (N + 3 - d)
    hne hf_nonneg hg_nonneg hg_sum hother hex
  simpa [weighted_series_sum, f, g] using hle

@[blueprint "lem:admissible-prefix-tail-endpoint-tendsto"
  (statement := /-- Let $d\in\mathbb N$ and $w,\beta,\gamma:\mathbb N\to\mathbb N$ satisfy \cref{def:construction-bounds}. If $c,t:\mathbb N\to\mathbb N$ both dominate $\beta$ pointwise, then the weighted sums obtained by following $c$ through level $N$ and $t$ afterward tend, as $N\to\infty$, to the weighted sum of $c$. -/)
  (proof := /-- For each fixed summand index, the corresponding weighted window is eventually contained in the prefix, so the summand for \cref{def:prefix-with-tail} is eventually equal to the summand for $c$. The absolute values of all these summands are bounded by the reciprocal weighted-window series for $\beta$, because both $c$ and $t$ dominate $\beta$ pointwise and weighted window products are monotone in each factor. The summability clause in \cref{def:construction-bounds} and Tannery's theorem therefore give the asserted convergence of \cref{def:weighted-series-sum}. -/)
  (title := /-- Prefix-tail endpoint convergence -/)
  (latexEnv := "lemma")]
lemma admissible_prefix_tail_endpoint_tendsto (d : ℕ) (w β γ c t : ℕ → ℕ)
    (h : construction_bounds d w β γ)
    (hc_lower : ∀ n : ℕ, β n ≤ c n)
    (ht_lower : ∀ n : ℕ, β n ≤ t n) :
    Tendsto (fun N : ℕ => weighted_series_sum d w (prefix_with_tail c t N) (fun _ => 1))
      atTop (𝓝 (weighted_series_sum d w c (fun _ => 1))) := by
  rcases h with ⟨hd_pos, hwlast, hβpos, hγpos, hβmono, hγmono, hβγ, hβsummable,
    hratio, hlimit⟩
  unfold weighted_series_sum
  refine tendsto_tsum_of_dominated_convergence hβsummable ?_ ?_
  · intro n
    refine Filter.EventuallyEq.tendsto ?_
    change ∀ᶠ N in atTop,
      weighted_reciprocal_term d w (prefix_with_tail c t N) (fun _ => 1) n =
        weighted_reciprocal_term d w c (fun _ => 1) n
    rw [eventually_atTop]
    refine ⟨n + d, ?_⟩
    intro N hN
    have hprod_eq : weighted_window_product d w (prefix_with_tail c t N) n =
        weighted_window_product d w c n := by
      unfold weighted_window_product
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hjlt : j < d := Finset.mem_range.mp hj
      have hle : n + j ≤ N := by omega
      simp [prefix_with_tail, hle]
    simp [weighted_reciprocal_term, hprod_eq]
  · exact Eventually.of_forall fun N n => by
      have hseq_lower : ∀ i : ℕ, β i ≤ prefix_with_tail c t N i := by
        intro i
        by_cases hi : i ≤ N
        · simp [prefix_with_tail, hi, hc_lower i]
        · simp [prefix_with_tail, hi, ht_lower i]
      have hprod_le_nat : weighted_window_product d w β n ≤
          weighted_window_product d w (prefix_with_tail c t N) n := by
        unfold weighted_window_product
        refine Finset.prod_le_prod ?_ ?_
        · intro j hj
          exact Nat.zero_le _
        · intro j hj
          exact Nat.pow_le_pow_left (hseq_lower (n + j)) (w j)
      have hprod_seq_pos_nat : 0 < weighted_window_product d w (prefix_with_tail c t N) n := by
        unfold weighted_window_product
        refine Finset.prod_pos ?_
        intro j hj
        exact pow_pos (lt_of_lt_of_le (hβpos (n + j)) (hseq_lower (n + j))) (w j)
      have hprod_seq_pos : 0 < (weighted_window_product d w (prefix_with_tail c t N) n : ℝ) := by
        exact_mod_cast hprod_seq_pos_nat
      have hprod_beta_pos_nat : 0 < weighted_window_product d w β n := by
        unfold weighted_window_product
        refine Finset.prod_pos ?_
        intro j hj
        exact pow_pos (hβpos (n + j)) (w j)
      have hprod_beta_pos : 0 < (weighted_window_product d w β n : ℝ) := by
        exact_mod_cast hprod_beta_pos_nat
      have hprod_le : (weighted_window_product d w β n : ℝ) ≤
          (weighted_window_product d w (prefix_with_tail c t N) n : ℝ) := by
        exact_mod_cast hprod_le_nat
      have hterm_le : (1 : ℝ) /
            (weighted_window_product d w (prefix_with_tail c t N) n : ℝ) ≤
          (1 : ℝ) / (weighted_window_product d w β n : ℝ) := by
        exact one_div_le_one_div_of_le hprod_beta_pos hprod_le
      have hterm_nonneg : 0 ≤ weighted_reciprocal_term d w (prefix_with_tail c t N) (fun _ => 1) n := by
        unfold weighted_reciprocal_term
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg]
      simpa [weighted_reciprocal_term] using hterm_le

@[blueprint "lem:admissible-prefix-tail-interval-child"
  (statement := /-- Fix a prefix level $N$. Suppose the adjacent-overlap inequality from \cref{def:admissible-adjacent-overlap-eventually} holds at $N$ for every admissible sequence. If $s$ is admissible and a real number $x$ lies in the prefix-tail interval of $s$ at level $N$, then there is a value $k$ with $\beta_{N+1}\le k\le\gamma_{N+1}$ such that $x$ lies in the child prefix-tail interval obtained by setting the $(N+1)$st coordinate equal to $k$. -/)
  (proof := /-- Let $B=\beta_{N+1}$ and $G=\gamma_{N+1}$. For $B\le k\le G$, write $L_k$ and $U_k$ for the lower and upper endpoints of the child interval with coordinate $k$. The endpoint with $k=B$ has upper endpoint equal to the parent's upper endpoint, while the endpoint with $k=G$ has lower endpoint equal to the parent's lower endpoint. Choose the largest $k\in[B,G]$ with $x\le U_k$. If $k=G$, the parent's lower endpoint gives $L_k\le x$. If $k<G$, maximality gives $U_{k+1}<x$, while the assumed adjacent-overlap inequality gives $L_k\le U_{k+1}$. Thus $L_k\le x\le U_k$, which is exactly membership in the chosen child interval. -/)
  (title := /-- One-step child interval selection -/)
  (latexEnv := "lemma")]
lemma admissible_prefix_tail_interval_child (d : ℕ) (w β γ s : ℕ → ℕ) (N : ℕ)
    (hβγ : ∀ n : ℕ, β n ≤ γ n)
    (hoverlap : ∀ a : ℕ → ℕ, admissible_box β γ a →
      a (N + 1) < γ (N + 1) →
        weighted_series_sum d w (prefix_with_tail a γ (N + 1)) (fun _ => 1) ≤
          weighted_series_sum d w
            (prefix_with_tail (Function.update a (N + 1) (a (N + 1) + 1)) β (N + 1))
            (fun _ => 1))
    (hs : admissible_box β γ s) {x : ℝ}
    (hx : x ∈ admissible_prefix_tail_interval d w β γ s N) :
    ∃ k : ℕ, β (N + 1) ≤ k ∧ k ≤ γ (N + 1) ∧
      x ∈ admissible_prefix_tail_interval d w β γ (Function.update s (N + 1) k) (N + 1) := by
  classical
  let B : ℕ := β (N + 1)
  let G : ℕ := γ (N + 1)
  let L : ℕ → ℝ := fun k =>
    weighted_series_sum d w (prefix_with_tail (Function.update s (N + 1) k) γ (N + 1))
      (fun _ => 1)
  let U : ℕ → ℝ := fun k =>
    weighted_series_sum d w (prefix_with_tail (Function.update s (N + 1) k) β (N + 1))
      (fun _ => 1)
  have hB_le_G : B ≤ G := by
    simpa [B, G] using hβγ (N + 1)
  have hU_B : U B = weighted_series_sum d w (prefix_with_tail s β N) (fun _ => 1) := by
    have hseq : prefix_with_tail (Function.update s (N + 1) B) β (N + 1) =
        prefix_with_tail s β N := by
      ext i
      by_cases hiN : i ≤ N
      · have hiN1 : i ≤ N + 1 := by omega
        have hine : i ≠ N + 1 := by omega
        simp [prefix_with_tail, hiN, hiN1, hine]
      · by_cases hieq : i = N + 1
        · subst i
          simp [prefix_with_tail, B]
        · have hiN1 : ¬ i ≤ N + 1 := by omega
          simp [prefix_with_tail, hiN, hiN1]
    simp [U, hseq]
  have hL_G : L G = weighted_series_sum d w (prefix_with_tail s γ N) (fun _ => 1) := by
    have hseq : prefix_with_tail (Function.update s (N + 1) G) γ (N + 1) =
        prefix_with_tail s γ N := by
      ext i
      by_cases hiN : i ≤ N
      · have hiN1 : i ≤ N + 1 := by omega
        have hine : i ≠ N + 1 := by omega
        simp [prefix_with_tail, hiN, hiN1, hine]
      · by_cases hieq : i = N + 1
        · subst i
          simp [prefix_with_tail, G]
        · have hiN1 : ¬ i ≤ N + 1 := by omega
          simp [prefix_with_tail, hiN, hiN1]
    simp [L, hseq]
  have hx_lower : weighted_series_sum d w (prefix_with_tail s γ N) (fun _ => 1) ≤ x := by
    simpa [admissible_prefix_tail_interval] using hx.1
  have hx_upper : x ≤ weighted_series_sum d w (prefix_with_tail s β N) (fun _ => 1) := by
    simpa [admissible_prefix_tail_interval] using hx.2
  let S : Finset ℕ := (Finset.Icc B G).filter (fun k => x ≤ U k)
  have hB_mem : B ∈ S := by
    simp [S, hB_le_G, hU_B, hx_upper]
  let k : ℕ := S.max' ⟨B, hB_mem⟩
  have hk_mem : k ∈ S := by
    simpa [k] using Finset.max'_mem S ⟨B, hB_mem⟩
  have hk_Icc : k ∈ Finset.Icc B G := (Finset.mem_filter.mp hk_mem).1
  have hxU : x ≤ U k := (Finset.mem_filter.mp hk_mem).2
  have hB_le_k : B ≤ k := (Finset.mem_Icc.mp hk_Icc).1
  have hk_le_G : k ≤ G := (Finset.mem_Icc.mp hk_Icc).2
  have hLx : L k ≤ x := by
    by_cases hkG : k = G
    · rw [hkG, hL_G]
      exact hx_lower
    · have hk_lt_G : k < G := lt_of_le_of_ne hk_le_G hkG
      have hk1_Icc : k + 1 ∈ Finset.Icc B G := by
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hk1_not_mem : k + 1 ∉ S := by
        intro hk1_mem
        have hk1_le_k : k + 1 ≤ k := by
          have hle_max := Finset.le_max' S (k + 1) hk1_mem
          simpa [k] using hle_max
        omega
      have hnot_x_le_U : ¬ x ≤ U (k + 1) := by
        intro hxle
        exact hk1_not_mem (by simpa [S, hk1_Icc, hxle])
      have hU_lt_x : U (k + 1) < x := lt_of_not_ge hnot_x_le_U
      have hsk_adm : admissible_box β γ (Function.update s (N + 1) k) := by
        intro i
        by_cases hi : i = N + 1
        · subst i
          simp [hB_le_k, hk_le_G, B, G]
        · simpa [Function.update_of_ne hi] using hs i
      have hsk_lt : (Function.update s (N + 1) k) (N + 1) < γ (N + 1) := by
        simpa [G] using hk_lt_G
      have hover := hoverlap (Function.update s (N + 1) k) hsk_adm hsk_lt
      have hLU : L k ≤ U (k + 1) := by
        simpa [L, U] using hover
      exact hLU.trans (le_of_lt hU_lt_x)
  refine ⟨k, ?_, ?_, ?_⟩
  · simpa [B] using hB_le_k
  · simpa [G] using hk_le_G
  · simpa [admissible_prefix_tail_interval, L, U] using And.intro hLx hxU

@[blueprint "lem:admissible-prefix-tail-interval-realization"
  (statement := /-- Let $d\in\mathbb N$ and $w,\beta,\gamma:\mathbb N\to\mathbb N$ satisfy \cref{def:construction-bounds}. Then there exists $M\in\mathbb N$ such that, for every $a:\mathbb N\to\mathbb N$ with $\beta_n\le a_n\le\gamma_n$ for all $n$, every point of the prefix-tail interval \cref{def:admissible-prefix-tail-interval} determined by $a$ at level $M$ belongs to \cref{def:rational-value-set}. -/)
  (proof := /-- Let $M$ be an index from \cref{lem:admissible-adjacent-intervals-overlap}. Starting from an admissible prefix $a$ and a point $x$ in its prefix-tail interval at level $M$, apply \cref{lem:admissible-prefix-tail-interval-child} recursively to choose each successive coordinate so that $x$ remains in the corresponding deeper prefix-tail interval. The resulting sequence $c$ is admissible because every chosen coordinate lies between the prescribed bounds. The approximating prefixes agree with $c$ on their finite prefix, so $x$ lies between the two endpoint sums obtained by following $c$ and then switching to $\gamma$ or to $\beta$. By \cref{lem:admissible-prefix-tail-endpoint-tendsto}, both endpoint sums tend to the weighted series of $c$; the squeeze theorem gives $x$ equal to that series. This is exactly membership in \cref{def:rational-value-set}. -/)
  (title := /-- Realization from prefix-tail intervals -/)
  (latexEnv := "lemma")]
lemma admissible_prefix_tail_interval_realization (d : ℕ) (w β γ : ℕ → ℕ)
    (h : construction_bounds d w β γ) :
    ∃ M : ℕ, ∀ a : ℕ → ℕ, admissible_box β γ a →
      admissible_prefix_tail_interval d w β γ a M ⊆ rational_value_set d w β γ := by
  classical
  have hbounds := h
  rcases h with ⟨hd_pos, hwlast, hβpos, hγpos, hβmono, hγmono, hβγ, hβsummable,
    hratio, hlimit⟩
  rcases admissible_adjacent_intervals_overlap d w β γ hbounds with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro a ha x hx
  let Good : ℕ → (ℕ → ℕ) → ℕ → Prop := fun N s k =>
    β (N + 1) ≤ k ∧ k ≤ γ (N + 1) ∧
      x ∈ admissible_prefix_tail_interval d w β γ (Function.update s (N + 1) k) (N + 1)
  let next : ℕ → (ℕ → ℕ) → ℕ := fun N s =>
    if hgood : ∃ k : ℕ, Good N s k then Classical.choose hgood else β (N + 1)
  let step : ℕ → (ℕ → ℕ) → ℕ → ℕ := fun N s =>
    Function.update s (N + 1) (next N s)
  let A : ℕ → ℕ → ℕ := fun n => Nat.rec a (fun m s => step (M + m) s) n
  have hA : ∀ n : ℕ,
      admissible_box β γ (A n) ∧
        x ∈ admissible_prefix_tail_interval d w β γ (A n) (M + n) := by
    intro n
    induction n with
    | zero =>
        simpa [A] using And.intro ha hx
    | succ n ih =>
        have hchild : ∃ k : ℕ, Good (M + n) (A n) k := by
          have hMN : M ≤ M + n := by omega
          have hoverlap := hM (M + n) hMN
          rcases admissible_prefix_tail_interval_child d w β γ (A n) (M + n) hβγ hoverlap
              ih.1 ih.2 with ⟨k, hkβ, hkγ, hkx⟩
          exact ⟨k, hkβ, hkγ, hkx⟩
        have hnext : Good (M + n) (A n) (next (M + n) (A n)) := by
          dsimp [next]
          rw [dif_pos hchild]
          exact Classical.choose_spec hchild
        have hadm : admissible_box β γ (Function.update (A n) (M + n + 1) (next (M + n) (A n))) := by
          intro i
          by_cases hi : i = M + n + 1
          · subst i
            simpa using (And.intro hnext.1 hnext.2.1)
          · simpa [Function.update_of_ne hi] using ih.1 i
        constructor
        · simpa [A, step, Nat.add_assoc] using hadm
        · simpa [A, step, Nat.add_assoc] using hnext.2.2
  let c : ℕ → ℕ := fun i => A (i - M) i
  have hc : admissible_box β γ c := by
    intro i
    simpa [c] using (hA (i - M)).1 i
  have hA_step_preserve : ∀ n i : ℕ, i ≤ M + n → A (n + 1) i = A n i := by
    intro n i hi
    have hne : i ≠ M + (n + 1) := by omega
    simp [A, step, Function.update_of_ne hne, Nat.add_assoc]
  have hA_stable : ∀ r n i : ℕ, r ≤ n → i ≤ M + r → A n i = A r i := by
    intro r n i hr hprefix
    induction n with
    | zero =>
        have hr0 : r = 0 := by omega
        subst r
        rfl
    | succ n ih =>
        by_cases hrn : r ≤ n
        · calc
            A (n + 1) i = A n i := hA_step_preserve n i (by omega)
            _ = A r i := ih hrn
        · have hr_succ : r = n + 1 := by omega
          subst r
          rfl
  have hprefix : ∀ n i : ℕ, i ≤ M + n → c i = A n i := by
    intro n i hi
    have hle_sub : i - M ≤ n := by omega
    have hi_sub : i ≤ M + (i - M) := by omega
    simpa [c] using (hA_stable (i - M) n i hle_sub hi_sub).symm
  have hx_c : ∀ n : ℕ,
      x ∈ admissible_prefix_tail_interval d w β γ c (M + n) := by
    intro n
    have hseqγ : prefix_with_tail c γ (M + n) = prefix_with_tail (A n) γ (M + n) := by
      ext i
      by_cases hi : i ≤ M + n
      · simp [prefix_with_tail, hi, hprefix n i hi]
      · simp [prefix_with_tail, hi]
    have hseqβ : prefix_with_tail c β (M + n) = prefix_with_tail (A n) β (M + n) := by
      ext i
      by_cases hi : i ≤ M + n
      · simp [prefix_with_tail, hi, hprefix n i hi]
      · simp [prefix_with_tail, hi]
    simpa [admissible_prefix_tail_interval, hseqγ, hseqβ] using (hA n).2
  have hc_lower : ∀ n : ℕ, β n ≤ c n := fun n => (hc n).1
  have hγ_tend := admissible_prefix_tail_endpoint_tendsto d w β γ c γ hbounds hc_lower hβγ
  have hβ_tend := admissible_prefix_tail_endpoint_tendsto d w β γ c β hbounds hc_lower (fun n => le_rfl)
  have hshift : Tendsto (fun n : ℕ => M + n) atTop atTop := by
    simpa [Nat.add_comm] using Filter.tendsto_add_atTop_nat M
  have hγ_tend_shift :
      Tendsto (fun n : ℕ => weighted_series_sum d w (prefix_with_tail c γ (M + n)) (fun _ => 1))
        atTop (𝓝 (weighted_series_sum d w c (fun _ => 1))) := hγ_tend.comp hshift
  have hβ_tend_shift :
      Tendsto (fun n : ℕ => weighted_series_sum d w (prefix_with_tail c β (M + n)) (fun _ => 1))
        atTop (𝓝 (weighted_series_sum d w c (fun _ => 1))) := hβ_tend.comp hshift
  have hx_tend : Tendsto (fun _ : ℕ => x) atTop
      (𝓝 (weighted_series_sum d w c (fun _ => 1))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hγ_tend_shift hβ_tend_shift ?_ ?_
    · exact Eventually.of_forall fun n => by
        simpa [admissible_prefix_tail_interval] using (hx_c n).1
    · exact Eventually.of_forall fun n => by
        simpa [admissible_prefix_tail_interval] using (hx_c n).2
  have hx_eq : x = weighted_series_sum d w c (fun _ => 1) := by
    exact tendsto_nhds_unique tendsto_const_nhds hx_tend
  exact ⟨c, hc, hx_eq⟩

@[blueprint "lem:admissible-finite-prefix-union"
  (statement := /-- Let $d\in\mathbb N$ and $w,\beta,\gamma:\mathbb N\to\mathbb N$ satisfy \cref{def:construction-bounds}. Then there exist $M\in\mathbb N$ and a nonempty finite set $F$ of pairs $(u,v)\in\mathbb R\times\mathbb R$ such that every $(u,v)\in F$ satisfies $u<v$, and the set $\operatorname{rational\_value\_set}(d,w,\beta,\gamma)$ of \cref{def:rational-value-set} is equal to $\bigcup_{(u,v)\in F}[u,v]$. -/)
  (proof := /-- Choose $M$ from \cref{lem:admissible-prefix-tail-interval-realization}. Let $s=\{0,\ldots,M\}$ and let $P$ be the finite Cartesian product of the integer intervals $[\beta_n,\gamma_n]$ for $n\in s$. For $p\in P$, extend $p$ to a sequence $a^p$ by using $p$ on $s$ and using $\beta$ outside $s$, and let $I_p$ be the prefix-tail interval of \cref{def:admissible-prefix-tail-interval} determined by $a^p$ at level $M$. Let $F$ be the finite image of $P$ under the map $p\mapsto$ the two endpoints of $I_p$; it is nonempty because $p_n=\beta_n$ is an admissible prefix by \cref{def:construction-bounds}. For every $p\in P$, the sequence $a^p$ lies in the box of \cref{def:admissible-box}. The endpoints of $I_p$ are strictly ordered: from the ratio condition in \cref{def:construction-bounds}, choose $N>M$ with $\beta_N<\gamma_N$; the summand whose last weighted coordinate is $N$ is strictly larger for the $\beta$-tail than for the $\gamma$-tail because $w_{d-1}\ge1$, while all other summands are ordered termwise and are dominated by the summable lower-bound series in \cref{def:construction-bounds}. Hence the two infinite sums have strict inequality. If $x$ belongs to \cref{def:rational-value-set}, choose an admissible sequence realizing it and restrict that sequence to $s$; monotonicity of the reciprocal window products places $x$ in the corresponding interval $I_p$. Conversely, every $x\in I_p$ belongs to \cref{def:rational-value-set} by \cref{lem:admissible-prefix-tail-interval-realization}. Therefore \cref{def:rational-value-set} is exactly the union of the intervals indexed by $F$. -/)
  (title := /-- Finite-prefix interval union -/)
  (latexEnv := "lemma")]
lemma admissible_finite_prefix_union (d : ℕ) (w β γ : ℕ → ℕ)
    (h : construction_bounds d w β γ) :
    ∃ M : ℕ, ∃ F : Finset (ℝ × ℝ), F.Nonempty ∧
      (∀ I : ℝ × ℝ, I ∈ F → I.1 < I.2) ∧
      rational_value_set d w β γ = ⋃ I ∈ F, Set.Icc I.1 I.2 := by
  classical
  have hbounds : construction_bounds d w β γ := h
  rcases h with ⟨hd_pos, hwlast, hβpos, hγpos, hβmono, hγmono, hβγ, hβsummable,
    hratio, hlimit⟩
  rcases admissible_prefix_tail_interval_realization d w β γ hbounds with ⟨M, hM⟩
  have hterm_le_of_le : ∀ {u v : ℕ → ℕ}, (∀ i : ℕ, β i ≤ u i) →
      (∀ i : ℕ, u i ≤ v i) → ∀ n : ℕ,
        weighted_reciprocal_term d w v (fun _ => 1) n ≤
          weighted_reciprocal_term d w u (fun _ => 1) n := by
    intro u v huβ huv n
    have hprod_le_nat : weighted_window_product d w u n ≤ weighted_window_product d w v n := by
      unfold weighted_window_product
      refine Finset.prod_le_prod ?_ ?_
      · intro j hj
        exact Nat.zero_le _
      · intro j hj
        exact Nat.pow_le_pow_left (huv (n + j)) (w j)
    have hprod_u_pos_nat : 0 < weighted_window_product d w u n := by
      unfold weighted_window_product
      refine Finset.prod_pos ?_
      intro j hj
      exact pow_pos (lt_of_lt_of_le (hβpos (n + j)) (huβ (n + j))) (w j)
    have hprod_u_pos : 0 < (weighted_window_product d w u n : ℝ) := by
      exact_mod_cast hprod_u_pos_nat
    have hprod_le : (weighted_window_product d w u n : ℝ) ≤
        (weighted_window_product d w v n : ℝ) := by
      exact_mod_cast hprod_le_nat
    unfold weighted_reciprocal_term
    simpa using one_div_le_one_div_of_le hprod_u_pos hprod_le
  have hsummable_of_lower : ∀ u : ℕ → ℕ, (∀ i : ℕ, β i ≤ u i) →
      Summable (fun n : ℕ => weighted_reciprocal_term d w u (fun _ => 1) n) := by
    intro u huβ
    have hnonneg : ∀ n : ℕ, 0 ≤ weighted_reciprocal_term d w u (fun _ => 1) n := by
      intro n
      unfold weighted_reciprocal_term
      positivity
    have hle_beta : ∀ n : ℕ, weighted_reciprocal_term d w u (fun _ => 1) n ≤
        (fun n : ℕ => (1 : ℝ) / (weighted_window_product d w β n : ℝ)) n := by
      intro n
      have hle := hterm_le_of_le (u := β) (v := u) (fun i => le_rfl) huβ n
      simpa [weighted_reciprocal_term] using hle
    exact Summable.of_nonneg_of_le hnonneg hle_beta hβsummable
  have hsum_le_of_le : ∀ {u v : ℕ → ℕ}, (∀ i : ℕ, β i ≤ u i) →
      (∀ i : ℕ, β i ≤ v i) → (∀ i : ℕ, u i ≤ v i) →
        weighted_series_sum d w v (fun _ => 1) ≤ weighted_series_sum d w u (fun _ => 1) := by
    intro u v huβ hvβ huv
    unfold weighted_series_sum
    exact (hsummable_of_lower v hvβ).tsum_le_tsum (hterm_le_of_le huβ huv)
      (hsummable_of_lower u huβ)
  have hmem_interval_of_prefix : ∀ a q : ℕ → ℕ, admissible_box β γ a →
      (∀ i : ℕ, i ≤ M → q i = a i) →
        weighted_series_sum d w a (fun _ => 1) ∈
          admissible_prefix_tail_interval d w β γ q M := by
    intro a q ha hq
    have hβ_a : ∀ i : ℕ, β i ≤ a i := fun i => (ha i).1
    have hβ_lower : ∀ i : ℕ, β i ≤ prefix_with_tail q γ M i := by
      intro i
      by_cases hi : i ≤ M
      · simpa [prefix_with_tail, hi, hq i hi] using (ha i).1
      · simpa [prefix_with_tail, hi] using hβγ i
    have hβ_upper : ∀ i : ℕ, β i ≤ prefix_with_tail q β M i := by
      intro i
      by_cases hi : i ≤ M
      · simpa [prefix_with_tail, hi, hq i hi] using (ha i).1
      · simp [prefix_with_tail, hi]
    have ha_le_lower : ∀ i : ℕ, a i ≤ prefix_with_tail q γ M i := by
      intro i
      by_cases hi : i ≤ M
      · simp [prefix_with_tail, hi, hq i hi]
      · simpa [prefix_with_tail, hi] using (ha i).2
    have hupper_le_a : ∀ i : ℕ, prefix_with_tail q β M i ≤ a i := by
      intro i
      by_cases hi : i ≤ M
      · simp [prefix_with_tail, hi, hq i hi]
      · simpa [prefix_with_tail, hi] using (ha i).1
    have hleft := hsum_le_of_le hβ_a hβ_lower ha_le_lower
    have hright := hsum_le_of_le hβ_upper hβ_a hupper_le_a
    simpa [admissible_prefix_tail_interval] using And.intro hleft hright
  have hratio_event : ∀ᶠ n in atTop, (β n : ℝ) / (γ n : ℝ) < 1 := by
    have hnhds : Set.Iio (1 : ℝ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by norm_num)
    exact hratio hnhds
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hratio_event
  let Nstar : ℕ := max K (M + d)
  have hK_le_Nstar : K ≤ Nstar := by
    dsimp [Nstar]
    exact le_max_left K (M + d)
  have hM_lt_Nstar : M < Nstar := by
    dsimp [Nstar]
    omega
  have hβ_lt_γ_Nstar : β Nstar < γ Nstar := by
    have hlt_ratio : (β Nstar : ℝ) / (γ Nstar : ℝ) < 1 := hK Nstar hK_le_Nstar
    have hγpos_real : 0 < (γ Nstar : ℝ) := by
      exact_mod_cast hγpos Nstar
    exact_mod_cast ((div_lt_one₀ hγpos_real).mp hlt_ratio)
  have hendpoint_strict : ∀ q : ℕ → ℕ, admissible_box β γ q →
      weighted_series_sum d w (prefix_with_tail q γ M) (fun _ => 1) <
        weighted_series_sum d w (prefix_with_tail q β M) (fun _ => 1) := by
    intro q hq
    let lower : ℕ → ℕ := prefix_with_tail q γ M
    let upper : ℕ → ℕ := prefix_with_tail q β M
    have hβ_lower : ∀ i : ℕ, β i ≤ lower i := by
      intro i
      by_cases hi : i ≤ M
      · simpa [lower, prefix_with_tail, hi] using (hq i).1
      · simpa [lower, prefix_with_tail, hi] using hβγ i
    have hβ_upper : ∀ i : ℕ, β i ≤ upper i := by
      intro i
      by_cases hi : i ≤ M
      · simpa [upper, prefix_with_tail, hi] using (hq i).1
      · simp [upper, prefix_with_tail, hi]
    have hupper_le_lower : ∀ i : ℕ, upper i ≤ lower i := by
      intro i
      by_cases hi : i ≤ M
      · simp [upper, lower, prefix_with_tail, hi]
      · simpa [upper, lower, prefix_with_tail, hi] using hβγ i
    let m : ℕ := Nstar + 1 - d
    have hm_last : m + (d - 1) = Nstar := by
      dsimp [m, Nstar]
      omega
    have hlast_mem : d - 1 ∈ Finset.range d := by
      simp
      omega
    have hprod_lt_nat : weighted_window_product d w upper m < weighted_window_product d w lower m := by
      unfold weighted_window_product
      refine Finset.prod_lt_prod ?_ ?_ ?_
      · intro j hj
        exact pow_pos (lt_of_lt_of_le (hβpos (m + j)) (hβ_upper (m + j))) (w j)
      · intro j hj
        exact Nat.pow_le_pow_left (hupper_le_lower (m + j)) (w j)
      · refine ⟨d - 1, hlast_mem, ?_⟩
        have hnot_tail : ¬ Nstar ≤ M := not_le_of_gt hM_lt_Nstar
        have hbase : upper (m + (d - 1)) < lower (m + (d - 1)) := by
          simpa [upper, lower, prefix_with_tail, hm_last, hnot_tail] using hβ_lt_γ_Nstar
        exact Nat.pow_lt_pow_left hbase (ne_of_gt hwlast)
    have hprod_upper_pos_nat : 0 < weighted_window_product d w upper m := by
      unfold weighted_window_product
      refine Finset.prod_pos ?_
      intro j hj
      exact pow_pos (lt_of_lt_of_le (hβpos (m + j)) (hβ_upper (m + j))) (w j)
    have hprod_upper_pos : 0 < (weighted_window_product d w upper m : ℝ) := by
      exact_mod_cast hprod_upper_pos_nat
    have hprod_lt : (weighted_window_product d w upper m : ℝ) <
        (weighted_window_product d w lower m : ℝ) := by
      exact_mod_cast hprod_lt_nat
    have hterm_le : ∀ n : ℕ,
        weighted_reciprocal_term d w lower (fun _ => 1) n ≤
          weighted_reciprocal_term d w upper (fun _ => 1) n :=
      hterm_le_of_le hβ_upper hupper_le_lower
    have hterm_lt : weighted_reciprocal_term d w lower (fun _ => 1) m <
        weighted_reciprocal_term d w upper (fun _ => 1) m := by
      unfold weighted_reciprocal_term
      simpa using one_div_lt_one_div_of_lt hprod_upper_pos hprod_lt
    unfold weighted_series_sum
    exact (hsummable_of_lower lower hβ_lower).tsum_lt_tsum hterm_le hterm_lt
      (hsummable_of_lower upper hβ_upper)
  let s : Finset ℕ := Finset.range (M + 1)
  let choices : Finset (∀ n : ℕ, n ∈ s → ℕ) :=
    s.pi (fun n => Finset.Icc (β n) (γ n))
  let seqOf : (∀ n : ℕ, n ∈ s → ℕ) → ℕ → ℕ := fun p n =>
    if hn : n ∈ s then p n hn else β n
  let pairOf : (∀ n : ℕ, n ∈ s → ℕ) → ℝ × ℝ := fun p =>
    (weighted_series_sum d w (prefix_with_tail (seqOf p) γ M) (fun _ => 1),
      weighted_series_sum d w (prefix_with_tail (seqOf p) β M) (fun _ => 1))
  let F : Finset (ℝ × ℝ) := choices.image pairOf
  have hseqOf_adm : ∀ p : ∀ n : ℕ, n ∈ s → ℕ, p ∈ choices → admissible_box β γ (seqOf p) := by
    intro p hp n
    by_cases hn : n ∈ s
    · have hp_mem : p n hn ∈ Finset.Icc (β n) (γ n) := by
        exact (Finset.mem_pi.mp hp) n hn
      simpa [seqOf, hn] using Finset.mem_Icc.mp hp_mem
    · constructor
      · simp [seqOf, hn]
      · simpa [seqOf, hn] using hβγ n
  refine ⟨M, F, ?_, ?_, ?_⟩
  · refine ⟨pairOf (fun n (_ : n ∈ s) => β n), ?_⟩
    have hp0 : (fun n (_ : n ∈ s) => β n) ∈ choices := by
      rw [Finset.mem_pi]
      intro n hn
      exact Finset.mem_Icc.mpr ⟨le_rfl, hβγ n⟩
    simpa [F] using (Finset.mem_image.mpr ⟨fun n (_ : n ∈ s) => β n, hp0, rfl⟩)
  · intro I hI
    rcases Finset.mem_image.mp hI with ⟨p, hp, rfl⟩
    simpa [pairOf] using hendpoint_strict (seqOf p) (hseqOf_adm p hp)
  · ext x
    constructor
    · intro hx
      rcases hx with ⟨a, ha, hx_eq⟩
      let p : ∀ n : ℕ, n ∈ s → ℕ := fun n _ => a n
      have hp : p ∈ choices := by
        rw [Finset.mem_pi]
        intro n hn
        exact Finset.mem_Icc.mpr (ha n)
      have hprefix : ∀ i : ℕ, i ≤ M → seqOf p i = a i := by
        intro i hi
        have his : i ∈ s := by
          simpa [s] using Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
        simp [seqOf, p, his]
      have hx_interval := hmem_interval_of_prefix a (seqOf p) ha hprefix
      have hpair_mem : pairOf p ∈ F := by
        simpa [F] using (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      rw [hx_eq]
      exact Set.mem_iUnion.mpr ⟨pairOf p,
        Set.mem_iUnion.mpr ⟨hpair_mem, by
          simpa [pairOf, admissible_prefix_tail_interval] using hx_interval⟩⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨I, hI⟩
      rcases Set.mem_iUnion.mp hI with ⟨hIF, hxI⟩
      rcases Finset.mem_image.mp hIF with ⟨p, hp, rfl⟩
      exact hM (seqOf p) (hseqOf_adm p hp) (by
        simpa [pairOf, admissible_prefix_tail_interval] using hxI)

@[blueprint "lem:admissible-sums-finite-union-intervals"
  (statement := /-- Let $d\in\mathbb N$ and let $w,\beta,\gamma:\mathbb N\to\mathbb N$ satisfy the construction bounds. Then there exists a nonempty finite set $F$ of pairs $(u,v)\in\mathbb R\times\mathbb R$ such that every $(u,v)\in F$ has $u<v$, and $\operatorname{rational\_value\_set}(d,w,\beta,\gamma)=\bigcup_{(u,v)\in F}[u,v]$. -/)
  (proof := /-- The finite-prefix theorem in \cref{lem:admissible-finite-prefix-union} supplies a natural number $M$ and a finite family of non-degenerate closed intervals whose union is exactly \cref{def:rational-value-set}. Discarding the auxiliary prefix length $M$ gives precisely the stated finite-union representation. -/)
  (title := /-- Interval filling for admissible sums -/)
  (latexEnv := "lemma")]
lemma admissible_sums_finite_union_intervals (d : ℕ) (w β γ : ℕ → ℕ)
    (h : construction_bounds d w β γ) :
    ∃ F : Finset (ℝ × ℝ), F.Nonempty ∧
      (∀ I : ℝ × ℝ, I ∈ F → I.1 < I.2) ∧
      rational_value_set d w β γ = ⋃ I ∈ F, Set.Icc I.1 I.2 := by
  rcases admissible_finite_prefix_union d w β γ h with ⟨_, F, hF⟩
  exact ⟨F, hF⟩

@[blueprint "lem:admissible-sums-contain-rational"
  (statement := /-- Let $d\in\mathbb N$ and let $w,\beta,\gamma:\mathbb N\to\mathbb N$ satisfy the construction bounds. Then there exists a sequence $a:\mathbb N\to\mathbb N$ with $\beta_n\le a_n\le \gamma_n$ for every $n$, such that the weighted series with numerator sequence identically equal to $1$ has rational value. -/)
  (proof := /-- By \cref{lem:admissible-sums-finite-union-intervals}, the admissible value set is a non-empty finite union of non-degenerate closed intervals. Choose one interval in this finite family. Since its endpoints are strictly ordered, density of the rationals in the real line gives a rational number inside the interval, hence inside the admissible value set. Unfolding \cref{def:rational-value-set}, this rational value is realized as the weighted series of an admissible sequence. -/)
  (title := /-- Rational value in the admissible set -/)
  (latexEnv := "lemma")]
lemma admissible_sums_contain_rational (d : ℕ) (w β γ : ℕ → ℕ)
    (h : construction_bounds d w β γ) :
    ∃ a : ℕ → ℕ, admissible_box β γ a ∧
      ∃ q : ℚ, weighted_series_sum d w a (fun _ => 1) = q := by
  rcases admissible_sums_finite_union_intervals d w β γ h with ⟨F, hF_nonempty, hF_intervals, hF_eq⟩
  rcases hF_nonempty with ⟨I, hIF⟩
  rcases exists_rat_btwn (hF_intervals I hIF) with ⟨q, hq_left, hq_right⟩
  have hq_mem_union : (q : ℝ) ∈ ⋃ J ∈ F, Set.Icc J.1 J.2 := by
    refine Set.mem_iUnion.2 ⟨I, ?_⟩
    refine Set.mem_iUnion.2 ⟨hIF, ?_⟩
    exact ⟨le_of_lt hq_left, le_of_lt hq_right⟩
  have hq_mem : (q : ℝ) ∈ rational_value_set d w β γ := by
    simpa [hF_eq] using hq_mem_union
  rcases (show ∃ a : ℕ → ℕ, admissible_box β γ a ∧
      (q : ℝ) = weighted_series_sum d w a (fun _ => 1) by
    simpa [rational_value_set] using hq_mem) with ⟨a, ha, hsum⟩
  exact ⟨a, ha, q, hsum.symm⟩

@[blueprint "lem:floor-construction-window-dominates-last"
  (statement := /-- If $d>0$, the sequence $a$ is positive, and the last weight satisfies $w_{d-1}\ge1$, then the last weighted factor in a length-$d$ window is bounded above by the whole weighted window product. -/)
  (proof := /-- The index $d-1$ lies in the range $\{0,\ldots,d-1\}$. Every weighted factor is at least $1$ because the sequence is positive. The product is therefore at least its $(d-1)$st factor, and the exponent condition $w_{d-1}\ge1$ makes that factor at least $a_{n+d-1}$. -/)
  (title := /-- Weighted windows dominate the last factor -/)
  (latexEnv := "lemma")]
lemma floor_construction_window_dominates_last (d : ℕ) (w a : ℕ → ℕ) (n : ℕ)
    (hd : 0 < d)
    (ha : positive_nat_seq a)
    (hwlast : 1 ≤ w (d - 1)) :
    a (n + (d - 1)) ≤ weighted_window_product d w a n := by
  unfold weighted_window_product
  have hmem : d - 1 ∈ Finset.range d := by
    exact Finset.mem_range.mpr (Nat.sub_lt hd (by decide))
  have hone : ∀ j ∈ Finset.range d, 1 ≤ a (n + j) ^ w j := by
    intro j hj
    have hpos : 0 < a (n + j) ^ w j := Nat.pow_pos (ha (n + j))
    omega
  have hsingle : a (n + (d - 1)) ^ w (d - 1) ≤
      ∏ j ∈ Finset.range d, a (n + j) ^ w j := by
    exact Finset.single_le_prod' hone hmem
  have hwne : w (d - 1) ≠ 0 := by
    omega
  have hbase : a (n + (d - 1)) ≤ a (n + (d - 1)) ^ w (d - 1) := by
    exact Nat.le_self_pow hwne _
  exact le_trans hbase hsingle

@[blueprint "lem:floor-construction-floor-rpow-lower-shift"
  (statement := /-- Let $C>1$ and $x\ge 0$. Then $\lfloor C^x\rfloor\ge (1-C^{-1})C^{x-1}$. -/)
  (proof := /-- Put $i=\lfloor x\rfloor$. Since $x-1<i$ and $i\le x$, monotonicity of $C^t$ gives $(1-C^{-1})C^{x-1}\le (1-C^{-1})C^i$. The standard floor estimate for integer powers gives $(1-C^{-1})C^i\le\lfloor C^i\rfloor$, and monotonicity of the floor applied to $C^i\le C^x$ gives the result. -/)
  (title := /-- Shifted lower floor bound for real powers -/)
  (latexEnv := "lemma")]
lemma floor_construction_floor_rpow_lower_shift (C : ℝ) (hC : 1 < C)
    (x : ℝ) (hx : 0 ≤ x) :
    (1 - C⁻¹) * C ^ (x - 1) ≤ (Nat.floor (C ^ x) : ℝ) := by
  let i : ℕ := Nat.floor x
  have hcoeff_nonneg : 0 ≤ 1 - C⁻¹ := by
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hC.le)
  have hxim1_le_i : x - 1 ≤ (i : ℝ) := by
    exact (Nat.sub_one_lt_floor x).le
  have hi_le_x : (i : ℝ) ≤ x := by
    simpa [i] using Nat.floor_le hx
  have hpow_left : C ^ (x - 1) ≤ C ^ (i : ℝ) := by
    exact Real.rpow_le_rpow_of_exponent_le hC.le hxim1_le_i
  have hfloor_i : (1 - C⁻¹) * C ^ (i : ℝ) ≤ (Nat.floor (C ^ (i : ℝ)) : ℝ) := by
    simpa [Real.rpow_natCast] using (mul_pow_le_nat_floor_pow hC i)
  have hpow_right : C ^ (i : ℝ) ≤ C ^ x := by
    exact Real.rpow_le_rpow_of_exponent_le hC.le hi_le_x
  have hfloor_mono : (Nat.floor (C ^ (i : ℝ)) : ℝ) ≤ (Nat.floor (C ^ x) : ℝ) := by
    exact_mod_cast Nat.floor_mono hpow_right
  calc
    (1 - C⁻¹) * C ^ (x - 1) ≤ (1 - C⁻¹) * C ^ (i : ℝ) :=
      mul_le_mul_of_nonneg_left hpow_left hcoeff_nonneg
    _ ≤ (Nat.floor (C ^ (i : ℝ)) : ℝ) := hfloor_i
    _ ≤ (Nat.floor (C ^ x) : ℝ) := hfloor_mono

@[blueprint "lem:floor-construction-lower-geometric-bound"
  (statement := /-- If $C>1$ and $c>1$, then the lower construction endpoint satisfies $(1-C^{-1})C^k\le \beta_k$ for every $k$. -/)
  (proof := /-- Apply \cref{lem:floor-construction-floor-rpow-lower-shift} to the exponent $c^{k+1}+(k+1)^2+1$. Since this exponent minus $1$ is at least $k$, monotonicity of $C^t$ and non-negativity of $1-C^{-1}$ give $(1-C^{-1})C^k\le (1-C^{-1})C^{c^{k+1}+(k+1)^2}$, which is bounded by the floor endpoint. -/)
  (title := /-- Geometric lower bound for lower endpoints -/)
  (latexEnv := "lemma")]
lemma floor_construction_lower_geometric_bound (c C : ℝ)
    (hC : 1 < C)
    (hc : 1 < c)
    (k : ℕ) :
    (1 - C⁻¹) * C ^ (k : ℝ) ≤ (lower_construction_bound C c k : ℝ) := by
  unfold lower_construction_bound
  let x : ℝ := c ^ (k + 1) + ((k : ℝ) + 1) ^ 2 + 1
  have hx : 0 ≤ x := by
    positivity
  have hfloor := floor_construction_floor_rpow_lower_shift C hC x hx
  have hcoeff_nonneg : 0 ≤ 1 - C⁻¹ := by
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hC.le)
  have hk_le : (k : ℝ) ≤ x - 1 := by
    dsimp [x]
    have hcpow_nonneg : 0 ≤ c ^ (k + 1) := by positivity
    have hsquare : 0 ≤ ((k : ℝ) + 1) ^ 2 := by positivity
    nlinarith
  have hpow : C ^ (k : ℝ) ≤ C ^ (x - 1) := by
    exact Real.rpow_le_rpow_of_exponent_le hC.le hk_le
  calc
    (1 - C⁻¹) * C ^ (k : ℝ) ≤ (1 - C⁻¹) * C ^ (x - 1) :=
      mul_le_mul_of_nonneg_left hpow hcoeff_nonneg
    _ ≤ (Nat.floor (C ^ x) : ℝ) := hfloor

@[blueprint "lem:floor-construction-upper-geometric-bound"
  (statement := /-- If $C>1$ and $c>1$, then the upper construction endpoint satisfies $(1-C^{-1})C^{c^{k+1}+(k+1)^2+k}\le \gamma_k$ for every $k$. -/)
  (proof := /-- Apply \cref{lem:floor-construction-floor-rpow-lower-shift} to the upper endpoint exponent $c^{k+1}+(k+1)^2+(k+1)$. Subtracting $1$ from this exponent gives $c^{k+1}+(k+1)^2+k$, which yields the asserted lower bound. -/)
  (title := /-- Geometric lower bound for upper endpoints -/)
  (latexEnv := "lemma")]
lemma floor_construction_upper_geometric_bound (c C : ℝ)
    (hC : 1 < C)
    (hc : 1 < c)
    (k : ℕ) :
    (1 - C⁻¹) * C ^ (c ^ (k + 1) + ((k : ℝ) + 1) ^ 2 + (k : ℝ)) ≤
      (upper_construction_bound C c k : ℝ) := by
  unfold upper_construction_bound
  let y : ℝ := c ^ (k + 1) + ((k : ℝ) + 1) ^ 2 + (k : ℝ)
  let x : ℝ := y + 1
  have hx : 0 ≤ x := by
    positivity
  have hfloor := floor_construction_floor_rpow_lower_shift C hC x hx
  have hx_sub : x - 1 = c ^ (k + 1) + ((k : ℝ) + 1) ^ 2 + (k : ℝ) := by
    dsimp [x, y]
    ring
  have hx_eq : x = c ^ (k + 1) + ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) := by
    dsimp [x, y]
    ring
  calc
    (1 - C⁻¹) * C ^ (c ^ (k + 1) + ((k : ℝ) + 1) ^ 2 + (k : ℝ)) =
        (1 - C⁻¹) * C ^ (x - 1) := by
      rw [hx_sub]
    _ ≤ (Nat.floor (C ^ x) : ℝ) := hfloor
    _ = (Nat.floor (C ^ (c ^ (k + 1) + ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1))) : ℝ) := by
      rw [hx_eq]

@[blueprint "lem:floor-construction-lower-exact-bound"
  (statement := /-- If $C>1$ and $c>1$, then $(1-C^{-1})C^{c^{k+1}+(k+1)^2}$ is a lower bound for the lower construction endpoint $\beta_k$. -/)
  (proof := /-- This is \cref{lem:floor-construction-floor-rpow-lower-shift} applied to the defining lower endpoint exponent $c^{k+1}+(k+1)^2+1$, whose shift by $-1$ is exactly $c^{k+1}+(k+1)^2$. -/)
  (title := /-- Exact lower floor-endpoint bound -/)
  (latexEnv := "lemma")]
lemma floor_construction_lower_exact_bound (c C : ℝ)
    (hC : 1 < C)
    (hc : 1 < c)
    (k : ℕ) :
    (1 - C⁻¹) * C ^ (c ^ (k + 1) + ((k : ℝ) + 1) ^ 2) ≤
      (lower_construction_bound C c k : ℝ) := by
  unfold lower_construction_bound
  let y : ℝ := c ^ (k + 1) + ((k : ℝ) + 1) ^ 2
  let x : ℝ := y + 1
  have hx : 0 ≤ x := by
    positivity
  have hfloor := floor_construction_floor_rpow_lower_shift C hC x hx
  have hx_sub : x - 1 = c ^ (k + 1) + ((k : ℝ) + 1) ^ 2 := by
    dsimp [x, y]
    ring
  have hx_eq : x = c ^ (k + 1) + ((k : ℝ) + 1) ^ 2 + 1 := by
    dsimp [x, y]
  calc
    (1 - C⁻¹) * C ^ (c ^ (k + 1) + ((k : ℝ) + 1) ^ 2) =
        (1 - C⁻¹) * C ^ (x - 1) := by
      rw [hx_sub]
    _ ≤ (Nat.floor (C ^ x) : ℝ) := hfloor
    _ = (Nat.floor (C ^ (c ^ (k + 1) + ((k : ℝ) + 1) ^ 2 + 1)) : ℝ) := by
      rw [hx_eq]

@[blueprint "lem:floor-construction-lower-upper-rpow-bound"
  (statement := /-- The lower construction endpoint is bounded above by the real power appearing in its defining floor. -/)
  (proof := /-- This is the elementary inequality $
\lfloor x\rfloor\le x$ applied to the non-negative real power defining the lower endpoint. -/)
  (title := /-- Upper real-power bound for lower endpoints -/)
  (latexEnv := "lemma")]
lemma floor_construction_lower_upper_rpow_bound (c C : ℝ)
    (hC : 1 < C)
    (hc : 1 < c)
    (k : ℕ) :
    (lower_construction_bound C c k : ℝ) ≤
      C ^ (c ^ (k + 1) + ((k : ℝ) + 1) ^ 2 + 1) := by
  unfold lower_construction_bound
  exact Nat.floor_le (by positivity)

@[blueprint "lem:floor-construction-upper-upper-rpow-bound"
  (statement := /-- The upper construction endpoint is bounded above by the real power appearing in its defining floor. -/)
  (proof := /-- This is the elementary inequality $
\lfloor x\rfloor\le x$ applied to the non-negative real power defining the upper endpoint. -/)
  (title := /-- Upper real-power bound for upper endpoints -/)
  (latexEnv := "lemma")]
lemma floor_construction_upper_upper_rpow_bound (c C : ℝ)
    (hC : 1 < C)
    (hc : 1 < c)
    (k : ℕ) :
    (upper_construction_bound C c k : ℝ) ≤
      C ^ (c ^ (k + 1) + ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1)) := by
  unfold upper_construction_bound
  exact Nat.floor_le (by positivity)

@[blueprint "lem:floor-construction-endpoint-basic-bounds"
  (statement := /-- If $C>1$ and $c>1$, then the floor-defined lower and upper endpoints are positive, monotone, and satisfy $\beta_n\le\gamma_n$ for every $n$. -/)
  (proof := /-- The exponents in both floor definitions are non-negative, and $C>1$ makes the corresponding real powers strictly larger than $1$, so both floors are positive. Monotonicity follows from monotonicity of the exponents, monotonicity of $C^x$ for $C>1$, and monotonicity of the floor. The upper exponent differs from the lower exponent by $n$, which is non-negative, so the same monotonicity gives $\beta_n\le\gamma_n$. -/)
  (title := /-- Basic bounds for the floor endpoints -/)
  (latexEnv := "lemma")]
lemma floor_construction_endpoint_basic_bounds (c C : ℝ)
    (hC : 1 < C)
    (hc : 1 < c) :
    positive_nat_seq (lower_construction_bound C c) ∧
    positive_nat_seq (upper_construction_bound C c) ∧
    Monotone (lower_construction_bound C c) ∧
    Monotone (upper_construction_bound C c) ∧
    (∀ n : ℕ, lower_construction_bound C c n ≤ upper_construction_bound C c n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    unfold lower_construction_bound
    rw [Nat.floor_pos]
    exact le_of_lt (Real.one_lt_rpow hC (by positivity))
  · intro n
    unfold upper_construction_bound
    rw [Nat.floor_pos]
    exact le_of_lt (Real.one_lt_rpow hC (by positivity))
  · intro n m hnm
    unfold lower_construction_bound
    refine Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hC.le ?_)
    have hpow : c ^ (n + 1) ≤ c ^ (m + 1) := by
      exact pow_le_pow_right₀ hc.le (Nat.succ_le_succ hnm)
    have hnle : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ hnm
    have hsquare : ((n : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by
      exact (sq_le_sq₀ (by positivity) (by positivity)).2 hnle
    nlinarith
  · intro n m hnm
    unfold upper_construction_bound
    refine Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hC.le ?_)
    have hpow : c ^ (n + 1) ≤ c ^ (m + 1) := by
      exact pow_le_pow_right₀ hc.le (Nat.succ_le_succ hnm)
    have hnle : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ hnm
    have hsquare : ((n : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by
      exact (sq_le_sq₀ (by positivity) (by positivity)).2 hnle
    nlinarith
  · intro n
    unfold lower_construction_bound upper_construction_bound
    refine Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hC.le ?_)
    have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
    nlinarith

@[blueprint "lem:floor-construction-reciprocal-summable"
  (statement := /-- Under $d>0$, $w_{d-1}\ge1$, $C>1$, and $c>1$, the reciprocal series of the lower endpoint weighted-window products is summable. -/)
  (proof := /-- The geometric endpoint lower bound \cref{lem:floor-construction-lower-geometric-bound} and the window comparison \cref{lem:floor-construction-window-dominates-last} show that each weighted window product dominates $(1-C^{-1})C^n$. Taking reciprocals bounds the summand by $(1-C^{-1})^{-1}(C^{-1})^n$, and this is a convergent geometric series because $C>1$. -/)
  (title := /-- Summability of lower-window reciprocals -/)
  (latexEnv := "lemma")]
lemma floor_construction_reciprocal_summable (d : ℕ) (w : ℕ → ℕ) (c C : ℝ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hC : 1 < C)
    (hc : 1 < c) :
    Summable (fun n : ℕ =>
      (1 : ℝ) / (weighted_window_product d w (lower_construction_bound C c) n : ℝ)) := by
  let A : ℝ := 1 - C⁻¹
  have hApos : 0 < A := by
    dsimp [A]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hC)
  have hA_nonneg : 0 ≤ A := hApos.le
  have hCpos : 0 < C := zero_lt_one.trans hC
  have hgeom_abs : |C⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr hCpos)]
    exact inv_lt_one_of_one_lt₀ hC
  have hgeom : Summable (fun n : ℕ => (C⁻¹) ^ n) :=
    summable_geometric_of_abs_lt_one hgeom_abs
  refine Summable.of_norm_bounded (hgeom.mul_left A⁻¹) ?_
  intro n
  have hpos_lower : positive_nat_seq (lower_construction_bound C c) := by
    intro k
    unfold lower_construction_bound
    rw [Nat.floor_pos]
    exact le_of_lt (Real.one_lt_rpow hC (by positivity))
  have hlast_prod_nat :=
    floor_construction_window_dominates_last d w (lower_construction_bound C c) n hd hpos_lower hwlast
  have hlast_prod :
      (lower_construction_bound C c (n + (d - 1)) : ℝ) ≤
        (weighted_window_product d w (lower_construction_bound C c) n : ℝ) := by
    exact_mod_cast hlast_prod_nat
  have hn_le_last : (n : ℝ) ≤ (n + (d - 1) : ℕ) := by
    exact_mod_cast Nat.le_add_right n (d - 1)
  have hpow_le_last : C ^ (n : ℝ) ≤ C ^ ((n + (d - 1) : ℕ) : ℝ) := by
    exact Real.rpow_le_rpow_of_exponent_le hC.le hn_le_last
  have hgeom_lower :=
    floor_construction_lower_geometric_bound c C hC hc (n + (d - 1))
  have hA_pow_le_lower :
      A * C ^ (n : ℝ) ≤ (lower_construction_bound C c (n + (d - 1)) : ℝ) := by
    calc
      A * C ^ (n : ℝ) ≤ A * C ^ ((n + (d - 1) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hpow_le_last hA_nonneg
      _ ≤ (lower_construction_bound C c (n + (d - 1)) : ℝ) := by
        simpa [A] using hgeom_lower
  have hden_le :
      A * C ^ (n : ℝ) ≤
        (weighted_window_product d w (lower_construction_bound C c) n : ℝ) :=
    le_trans hA_pow_le_lower hlast_prod
  have hden_pos : 0 < A * C ^ (n : ℝ) := by
    exact mul_pos hApos (Real.rpow_pos_of_pos hCpos _)
  have hrecip := one_div_le_one_div_of_le hden_pos hden_le
  have hrewrite : 1 / (A * C ^ (n : ℝ)) = A⁻¹ * (C⁻¹) ^ n := by
    simp [div_eq_mul_inv, Real.rpow_natCast, inv_pow, mul_comm]
  have hterm_nonneg :
      0 ≤ (1 : ℝ) / (weighted_window_product d w (lower_construction_bound C c) n : ℝ) := by
    exact one_div_nonneg.mpr (Nat.cast_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg]
  exact hrecip.trans_eq hrewrite

@[blueprint "lem:floor-construction-endpoint-ratio-tendsto-zero"
  (statement := /-- If $C>1$ and $c>1$, then the ratio of the lower endpoint to the upper endpoint tends to $0$. -/)
  (proof := /-- The numerator is bounded above by the real power defining the lower endpoint, while \cref{lem:floor-construction-upper-geometric-bound} bounds the denominator below by $(1-C^{-1})$ times the upper exponent with one subtracted. The quotient is therefore bounded by $(C(1-C^{-1})^{-1})(C^{-1})^n$, which tends to $0$ because $C>1$. The squeeze theorem gives the desired limit. -/)
  (title := /-- Endpoint ratio tends to zero -/)
  (latexEnv := "lemma")]
lemma floor_construction_endpoint_ratio_tendsto_zero (c C : ℝ)
    (hC : 1 < C)
    (hc : 1 < c) :
    Tendsto (fun n : ℕ =>
      (lower_construction_bound C c n : ℝ) /
        (upper_construction_bound C c n : ℝ)) atTop (𝓝 0) := by
  let A : ℝ := 1 - C⁻¹
  have hApos : 0 < A := by
    dsimp [A]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hC)
  have hCpos : 0 < C := zero_lt_one.trans hC
  have hgeom_tend : Tendsto (fun n : ℕ => (C⁻¹) ^ n) atTop (𝓝 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hCpos.le)
      (inv_lt_one_of_one_lt₀ hC)
  have hbound_tend : Tendsto (fun n : ℕ => (C * A⁻¹) * (C⁻¹) ^ n) atTop (𝓝 0) := by
    simpa using hgeom_tend.const_mul (C * A⁻¹)
  refine squeeze_zero' ?_ ?_ hbound_tend
  · exact Filter.Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · refine Filter.Eventually.of_forall ?_
    intro n
    let E : ℝ := c ^ (n + 1) + ((n : ℝ) + 1) ^ 2
    have hnum_le : (lower_construction_bound C c n : ℝ) ≤ C ^ (E + 1) := by
      unfold lower_construction_bound
      exact Nat.floor_le (by positivity)
    have hden_lower_raw := floor_construction_upper_geometric_bound c C hC hc n
    have hden_lower : A * C ^ (E + (n : ℝ)) ≤ (upper_construction_bound C c n : ℝ) := by
      simpa [A, E, add_assoc, add_comm, add_left_comm] using hden_lower_raw
    have hden_pos : 0 < A * C ^ (E + (n : ℝ)) := by
      exact mul_pos hApos (Real.rpow_pos_of_pos hCpos _)
    have hnum_nonneg : 0 ≤ C ^ (E + 1) := by
      exact (Real.rpow_pos_of_pos hCpos _).le
    calc
      (lower_construction_bound C c n : ℝ) / (upper_construction_bound C c n : ℝ) ≤
          C ^ (E + 1) / (upper_construction_bound C c n : ℝ) :=
        div_le_div_of_nonneg_right hnum_le (Nat.cast_nonneg _)
      _ ≤ C ^ (E + 1) / (A * C ^ (E + (n : ℝ))) :=
        div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_lower
      _ = (C * A⁻¹) * (C⁻¹) ^ n := by
        have hone_sub : C ^ (1 - (n : ℝ)) = C * (C⁻¹) ^ n := by
          rw [Real.rpow_sub_natCast (ne_of_gt hCpos) 1 n]
          simp [div_eq_mul_inv, inv_pow]
        calc
          C ^ (E + 1) / (A * C ^ (E + (n : ℝ))) =
              A⁻¹ * (C ^ (E + 1) / C ^ (E + (n : ℝ))) := by
            rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
            ring
          _ = A⁻¹ * C ^ ((E + 1) - (E + (n : ℝ))) := by
            rw [← Real.rpow_sub hCpos]
          _ = A⁻¹ * C ^ (1 - (n : ℝ)) := by
            have harg : (E + 1) - (E + (n : ℝ)) = 1 - (n : ℝ) := by ring
            rw [harg]
          _ = A⁻¹ * (C * (C⁻¹) ^ n) := by
            rw [hone_sub]
          _ = (C * A⁻¹) * (C⁻¹) ^ n := by
            ring

@[blueprint "lem:floor-construction-bounds-without-limit"
  (statement := /-- Under the hypotheses $d>0$, $w_{d-1}\ge 1$, $C>1$, and $c>1$, the floor-defined lower and upper construction endpoints satisfy every component of the construction bounds except the final construction-limit condition. -/)
  (proof := /-- The positivity, monotonicity, and pointwise containment properties of the two endpoint sequences are supplied by \cref{lem:floor-construction-endpoint-basic-bounds}. The reciprocal summability component is supplied by \cref{lem:floor-construction-reciprocal-summable}, and the vanishing endpoint-ratio component is supplied by \cref{lem:floor-construction-endpoint-ratio-tendsto-zero}. Combining these facts with the hypotheses $d>0$ and $w_{d-1}\ge1$ gives all construction-bound components except the construction-limit condition. -/)
  (title := /-- Floor endpoint bounds before the limit condition -/)
  (latexEnv := "lemma")]
lemma floor_construction_bounds_without_limit (d : ℕ) (w : ℕ → ℕ) (c C : ℝ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hC : 1 < C)
    (hc : 1 < c) :
    0 < d ∧
    1 ≤ w (d - 1) ∧
    positive_nat_seq (lower_construction_bound C c) ∧
    positive_nat_seq (upper_construction_bound C c) ∧
    Monotone (lower_construction_bound C c) ∧
    Monotone (upper_construction_bound C c) ∧
    (∀ n : ℕ, lower_construction_bound C c n ≤ upper_construction_bound C c n) ∧
    Summable (fun n : ℕ =>
      (1 : ℝ) / (weighted_window_product d w (lower_construction_bound C c) n : ℝ)) ∧
    Tendsto (fun n : ℕ =>
      (lower_construction_bound C c n : ℝ) /
        (upper_construction_bound C c n : ℝ)) atTop (𝓝 0) := by
  rcases floor_construction_endpoint_basic_bounds c C hC hc with
    ⟨hlower_pos, hupper_pos, hlower_mono, hupper_mono, hlower_upper⟩
  exact ⟨hd, hwlast, hlower_pos, hupper_pos, hlower_mono, hupper_mono,
    hlower_upper, floor_construction_reciprocal_summable d w c C hd hwlast hC hc,
    floor_construction_endpoint_ratio_tendsto_zero c C hC hc⟩

@[blueprint "lem:floor-construction-scaled-root-identity"
  (statement := /-- If $c$ satisfies the construction root equation, then multiplying the weighted root sum by $c^{n+1}$ gives $(c-1)\sum_{j<d}w_jc^{n+j+1}=c^{n+d}$. -/)
  (proof := /-- Expanding \cref{def:construction-root-polynomial-value} gives $(c-1)\sum_{j<d}w_jc^j=c^{d-1}$. Multiplying by $c^{n+1}$ and using $c^{n+j+1}=c^{n+1}c^j$ inside the finite sum gives the asserted shifted identity. -/)
  (title := /-- Shifted construction-root identity -/)
  (latexEnv := "lemma")]
lemma floor_construction_scaled_root_identity (d : ℕ) (w : ℕ → ℕ) (c : ℝ) (n : ℕ)
    (hd : 0 < d)
    (hroot : construction_root_polynomial_value d w c = 0) :
    (c - 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * c ^ (n + j + 1)) = c ^ (n + d) := by
  have hroot_eq : (c - 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * c ^ j) = c ^ (d - 1) := by
    unfold construction_root_polynomial_value at hroot
    nlinarith
  have hsum_factor :
      (∑ j ∈ Finset.range d, (w j : ℝ) * c ^ (n + j + 1)) =
        c ^ (n + 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * c ^ j) := by
    symm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hpow : c ^ (n + j + 1) = c ^ (n + 1) * c ^ j := by
      rw [← pow_add]
      congr 1
      omega
    calc
      c ^ (n + 1) * ((w j : ℝ) * c ^ j) = (w j : ℝ) * (c ^ (n + 1) * c ^ j) := by
        ring
      _ = (w j : ℝ) * c ^ (n + j + 1) := by
        rw [← hpow]
  calc
    (c - 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * c ^ (n + j + 1)) =
        (c - 1) * (c ^ (n + 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * c ^ j)) := by
      rw [hsum_factor]
    _ = c ^ (n + 1) * ((c - 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * c ^ j)) := by
      ring
    _ = c ^ (n + 1) * c ^ (d - 1) := by
      rw [hroot_eq]
    _ = c ^ (n + d) := by
      rw [← pow_add]
      congr 1
      omega

@[blueprint "lem:floor-construction-beta-gamma-ratio-lower"
  (statement := /-- The ratio $\beta_{n+j}/\gamma_{n+j+1}$ is bounded below by the quotient of the corresponding explicit real-power lower and upper bounds. -/)
  (proof := /-- The numerator lower bound is \cref{lem:floor-construction-lower-exact-bound}, and the denominator upper bound is \cref{lem:floor-construction-upper-upper-rpow-bound}. Since the denominator endpoint is positive, monotonicity of division gives the claimed ratio lower bound. -/)
  (title := /-- Lower bound for the beta-gamma ratio -/)
  (latexEnv := "lemma")]
lemma floor_construction_beta_gamma_ratio_lower (c C : ℝ)
    (hC : 1 < C)
    (hc : 1 < c)
    (n j : ℕ) :
    ((1 - C⁻¹) * C ^ (c ^ (n + j + 1) + (((n + j : ℕ) : ℝ) + 1) ^ 2)) /
      C ^ (c ^ (n + j + 1 + 1) + (((n + j + 1 : ℕ) : ℝ) + 1) ^ 2 +
        (((n + j + 1 : ℕ) : ℝ) + 1)) ≤
      (lower_construction_bound C c (n + j) : ℝ) /
        (upper_construction_bound C c (n + j + 1) : ℝ) := by
  have hnum := floor_construction_lower_exact_bound c C hC hc (n + j)
  have hden := floor_construction_upper_upper_rpow_bound c C hC hc (n + j + 1)
  have hden_pos_nat : 0 < upper_construction_bound C c (n + j + 1) := by
    unfold upper_construction_bound
    rw [Nat.floor_pos]
    exact le_of_lt (Real.one_lt_rpow hC (by positivity))
  have hden_pos : 0 < (upper_construction_bound C c (n + j + 1) : ℝ) := by
    exact_mod_cast hden_pos_nat
  have hpow_nonneg :
      0 ≤ C ^ (c ^ (n + j + 1 + 1) + (((n + j + 1 : ℕ) : ℝ) + 1) ^ 2 +
        (((n + j + 1 : ℕ) : ℝ) + 1)) := by
    exact (Real.rpow_pos_of_pos (zero_lt_one.trans hC) _).le
  calc
    ((1 - C⁻¹) * C ^ (c ^ (n + j + 1) + (((n + j : ℕ) : ℝ) + 1) ^ 2)) /
        C ^ (c ^ (n + j + 1 + 1) + (((n + j + 1 : ℕ) : ℝ) + 1) ^ 2 +
          (((n + j + 1 : ℕ) : ℝ) + 1)) ≤
        (lower_construction_bound C c (n + j) : ℝ) /
          C ^ (c ^ (n + j + 1 + 1) + (((n + j + 1 : ℕ) : ℝ) + 1) ^ 2 +
            (((n + j + 1 : ℕ) : ℝ) + 1)) := by
      exact div_le_div_of_nonneg_right hnum hpow_nonneg
    _ ≤ (lower_construction_bound C c (n + j) : ℝ) /
        (upper_construction_bound C c (n + j + 1) : ℝ) := by
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden

@[blueprint "lem:floor-construction-beta-beta-ratio-lower"
  (statement := /-- The ratio $\beta_{n+d-1}/\beta_{n+d}$ is bounded below by the quotient of the corresponding explicit lower and upper real-power bounds. -/)
  (proof := /-- The numerator lower bound is \cref{lem:floor-construction-lower-exact-bound}, and the denominator upper bound is \cref{lem:floor-construction-lower-upper-rpow-bound}. Since the lower endpoint in the denominator is positive, monotonicity of division gives the claimed ratio lower bound. -/)
  (title := /-- Lower bound for the beta-beta ratio -/)
  (latexEnv := "lemma")]
lemma floor_construction_beta_beta_ratio_lower (c C : ℝ)
    (hC : 1 < C)
    (hc : 1 < c)
    (n d : ℕ) :
    ((1 - C⁻¹) * C ^ (c ^ (n + d - 1 + 1) + (((n + d - 1 : ℕ) : ℝ) + 1) ^ 2)) /
      C ^ (c ^ (n + d + 1) + (((n + d : ℕ) : ℝ) + 1) ^ 2 + 1) ≤
      (lower_construction_bound C c (n + d - 1) : ℝ) /
        (lower_construction_bound C c (n + d) : ℝ) := by
  have hnum := floor_construction_lower_exact_bound c C hC hc (n + d - 1)
  have hden := floor_construction_lower_upper_rpow_bound c C hC hc (n + d)
  have hden_pos_nat : 0 < lower_construction_bound C c (n + d) := by
    unfold lower_construction_bound
    rw [Nat.floor_pos]
    exact le_of_lt (Real.one_lt_rpow hC (by positivity))
  have hden_pos : 0 < (lower_construction_bound C c (n + d) : ℝ) := by
    exact_mod_cast hden_pos_nat
  have hpow_nonneg :
      0 ≤ C ^ (c ^ (n + d + 1) + (((n + d : ℕ) : ℝ) + 1) ^ 2 + 1) := by
    exact (Real.rpow_pos_of_pos (zero_lt_one.trans hC) _).le
  calc
    ((1 - C⁻¹) * C ^ (c ^ (n + d - 1 + 1) + (((n + d - 1 : ℕ) : ℝ) + 1) ^ 2)) /
        C ^ (c ^ (n + d + 1) + (((n + d : ℕ) : ℝ) + 1) ^ 2 + 1) ≤
        (lower_construction_bound C c (n + d - 1) : ℝ) /
          C ^ (c ^ (n + d + 1) + (((n + d : ℕ) : ℝ) + 1) ^ 2 + 1) := by
      exact div_le_div_of_nonneg_right hnum hpow_nonneg
    _ ≤ (lower_construction_bound C c (n + d - 1) : ℝ) /
        (lower_construction_bound C c (n + d) : ℝ) := by
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden

@[blueprint "lem:floor-construction-scaled-root-split-last"
  (statement := /-- The shifted construction-root identity may be split into the range $j<d-1$ and the last index $d-1$. -/)
  (proof := /-- Apply \cref{lem:floor-construction-scaled-root-identity} and rewrite the sum over $\{0,\ldots,d-1\}$ as the sum over $\{0,\ldots,d-2\}$ plus the last term. Since $d>0$, the last shifted exponent is $n+d$. -/)
  (title := /-- Split shifted root identity at the last index -/)
  (latexEnv := "lemma")]
lemma floor_construction_scaled_root_split_last (d : ℕ) (w : ℕ → ℕ) (c : ℝ) (n : ℕ)
    (hd : 0 < d)
    (hroot : construction_root_polynomial_value d w c = 0) :
    (c - 1) * (∑ j ∈ Finset.range (d - 1), (w j : ℝ) * c ^ (n + j + 1)) +
      (c - 1) * ((w (d - 1) : ℝ) * c ^ (n + d)) = c ^ (n + d) := by
  have hscaled := floor_construction_scaled_root_identity d w c n hd hroot
  have hd_eq : d = d - 1 + 1 := by
    omega
  rw [hd_eq, Finset.sum_range_succ] at hscaled
  have hnd : n + (d - 1 + 1) = n + d := by
    congr 1
    omega
  have hlast : n + (d - 1) + 1 = n + d := by
    omega
  have hscaled' :
      (c - 1) * ((∑ j ∈ Finset.range (d - 1), (w j : ℝ) * c ^ (n + j + 1)) +
        (w (d - 1) : ℝ) * c ^ (n + d)) = c ^ (n + d) := by
    simpa [hnd, hlast] using hscaled
  calc
    (c - 1) * (∑ j ∈ Finset.range (d - 1), (w j : ℝ) * c ^ (n + j + 1)) +
        (c - 1) * ((w (d - 1) : ℝ) * c ^ (n + d)) =
        (c - 1) * ((∑ j ∈ Finset.range (d - 1), (w j : ℝ) * c ^ (n + j + 1)) +
          (w (d - 1) : ℝ) * c ^ (n + d)) := by
      ring
    _ = c ^ (n + d) := hscaled'

@[blueprint "lem:floor-construction-mul-rpow-nat"
  (statement := /-- For $C>0$, the $m$th power of $A C^p$ is $A^m C^{mp}$. -/)
  (proof := /-- Use the natural-power rule for a product and the real-power rule $(C^p)^m=C^{mp}$. -/)
  (title := /-- Natural powers of a scaled real power -/)
  (latexEnv := "lemma")]
lemma floor_construction_mul_rpow_nat (A C : ℝ)
    (hCpos : 0 < C)
    (m : ℕ)
    (p : ℝ) :
    (A * C ^ p) ^ m = A ^ m * C ^ ((m : ℝ) * p) := by
  calc
    (A * C ^ p) ^ m = A ^ m * (C ^ p) ^ m := by
      rw [mul_pow]
    _ = A ^ m * C ^ (p * (m : ℝ)) := by
      rw [← Real.rpow_mul_natCast hCpos.le p m]
    _ = A ^ m * C ^ ((m : ℝ) * p) := by
      ring_nf

@[blueprint "lem:floor-construction-beta-gamma-ratio-simplified-lower"
  (statement := /-- The ratio $\beta_{n+j}/\gamma_{n+j+1}$ is bounded below by $(1-C^{-1})C^{-(c-1)c^{n+j+1}-(3(n+j+1)+2)}$. -/)
  (proof := /-- Start from \cref{lem:floor-construction-beta-gamma-ratio-lower}. Combining the quotient of real powers gives a single exponent, and the identity $c^{m+2}=c^{m+1}c$ with $m=n+j$ simplifies that exponent to the stated form. -/)
  (title := /-- Simplified lower bound for beta-gamma ratios -/)
  (latexEnv := "lemma")]
lemma floor_construction_beta_gamma_ratio_simplified_lower (c C : ℝ)
    (hC : 1 < C)
    (hc : 1 < c)
    (n j : ℕ) :
    (1 - C⁻¹) * C ^ (-(c - 1) * c ^ (n + j + 1) -
        (3 * (((n + j : ℕ) : ℝ) + 1) + 2)) ≤
      (lower_construction_bound C c (n + j) : ℝ) /
        (upper_construction_bound C c (n + j + 1) : ℝ) := by
  let A : ℝ := 1 - C⁻¹
  let B : ℝ := c ^ (n + j + 1) + (((n + j : ℕ) : ℝ) + 1) ^ 2
  let G : ℝ := c ^ (n + j + 1 + 1) + (((n + j + 1 : ℕ) : ℝ) + 1) ^ 2 +
    (((n + j + 1 : ℕ) : ℝ) + 1)
  let S : ℝ := -(c - 1) * c ^ (n + j + 1) - (3 * (((n + j : ℕ) : ℝ) + 1) + 2)
  have hratio := floor_construction_beta_gamma_ratio_lower c C hC hc n j
  have hpow_succ : c ^ (n + j + 1 + 1) = c ^ (n + j + 1) * c := by
    rw [pow_succ]
  have hcast_succ : (((n + j + 1 : ℕ) : ℝ) + 1) = (((n + j : ℕ) : ℝ) + 1) + 1 := by
    norm_num
  have harg : B - G = S := by
    dsimp [B, G, S]
    rw [hpow_succ, hcast_succ]
    ring
  have hquot : (A * C ^ B) / C ^ G = A * C ^ S := by
    calc
      (A * C ^ B) / C ^ G = A * (C ^ B / C ^ G) := by
        ring
      _ = A * C ^ (B - G) := by
        rw [← Real.rpow_sub (zero_lt_one.trans hC)]
      _ = A * C ^ S := by
        rw [harg]
  rw [← hquot]
  simpa [A, B, G] using hratio

@[blueprint "lem:floor-construction-beta-beta-ratio-simplified-lower"
  (statement := /-- For $d>0$, the ratio $\beta_{n+d-1}/\beta_{n+d}$ is bounded below by $(1-C^{-1})C^{-(c-1)c^{n+d}-(2(n+d)+2)}$. -/)
  (proof := /-- Start from \cref{lem:floor-construction-beta-beta-ratio-lower}. Since $d>0$, the lower numerator exponent is indexed by $n+d$. Combining the quotient of real powers and using $c^{n+d+1}=c^{n+d}c$ gives the stated exponent. -/)
  (title := /-- Simplified lower bound for the beta-beta ratio -/)
  (latexEnv := "lemma")]
lemma floor_construction_beta_beta_ratio_simplified_lower (c C : ℝ)
    (hC : 1 < C)
    (hc : 1 < c)
    (n d : ℕ)
    (hd : 0 < d) :
    (1 - C⁻¹) * C ^ (-(c - 1) * c ^ (n + d) - (2 * (((n + d : ℕ) : ℝ)) + 2)) ≤
      (lower_construction_bound C c (n + d - 1) : ℝ) /
        (lower_construction_bound C c (n + d) : ℝ) := by
  let A : ℝ := 1 - C⁻¹
  let B : ℝ := c ^ (n + d - 1 + 1) + (((n + d - 1 : ℕ) : ℝ) + 1) ^ 2
  let G : ℝ := c ^ (n + d + 1) + (((n + d : ℕ) : ℝ) + 1) ^ 2 + 1
  let S : ℝ := -(c - 1) * c ^ (n + d) - (2 * (((n + d : ℕ) : ℝ)) + 2)
  have hratio := floor_construction_beta_beta_ratio_lower c C hC hc n d
  have hnd1 : n + d - 1 + 1 = n + d := by
    omega
  have hcast_prev : (((n + d - 1 : ℕ) : ℝ) + 1) = ((n + d : ℕ) : ℝ) := by
    exact_mod_cast hnd1
  have hpow_succ : c ^ (n + d + 1) = c ^ (n + d) * c := by
    rw [pow_succ]
  have harg : B - G = S := by
    dsimp [B, G, S]
    rw [hnd1, hcast_prev, hpow_succ]
    ring
  have hquot : (A * C ^ B) / C ^ G = A * C ^ S := by
    calc
      (A * C ^ B) / C ^ G = A * (C ^ B / C ^ G) := by
        ring
      _ = A * C ^ (B - G) := by
        rw [← Real.rpow_sub (zero_lt_one.trans hC)]
      _ = A * C ^ S := by
        rw [harg]
  rw [← hquot]
  simpa [A, B, G] using hratio

@[blueprint "lem:floor-construction-limit-exponent-eventually-ge"
  (statement := /-- After applying the construction root equation, the explicit exponent in the construction-limit lower bound eventually dominates $n$. -/)
  (proof := /-- The shifted split root identity \cref{lem:floor-construction-scaled-root-split-last} cancels the exponential terms in $c^{n+j+1}$. The remaining expression is $(n+d)^2$ minus a finite weighted linear error. Bounding every linear error by a common constant multiple of $n+1$ shows that this quadratic expression is eventually at least $n$. -/)
  (title := /-- Eventual positivity of the limit exponent -/)
  (latexEnv := "lemma")]
lemma floor_construction_limit_exponent_eventually_ge (d : ℕ) (w : ℕ → ℕ) (c : ℝ)
    (hd : 0 < d)
    (hroot : construction_root_polynomial_value d w c = 0) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ≤
        (∑ j ∈ Finset.range (d - 1), (w j : ℝ) *
          (-(c - 1) * c ^ (n + j + 1) -
            (3 * (((n + j : ℕ) : ℝ) + 1) + 2))) +
        (w (d - 1) : ℝ) * (-(c - 1) * c ^ (n + d) -
          (2 * (((n + d : ℕ) : ℝ)) + 2)) +
        (c ^ (n + d) + (((n + d : ℕ) : ℝ)) ^ 2) := by
  let Werr : ℝ := (∑ j ∈ Finset.range (d - 1), (w j : ℝ)) + (w (d - 1) : ℝ)
  let Dconst : ℝ := 3 * (d : ℝ) + 5
  let Bconst : ℝ := Werr * Dconst
  obtain ⟨N, hN⟩ := exists_nat_ge (Bconst + 2)
  refine Filter.eventually_atTop.2 ⟨N, ?_⟩
  intro n hn
  have hsplit := floor_construction_scaled_root_split_last d w c n hd hroot
  have hsum_decomp :
      (∑ j ∈ Finset.range (d - 1), (w j : ℝ) *
        (-(c - 1) * c ^ (n + j + 1) -
          (3 * (((n + j : ℕ) : ℝ) + 1) + 2))) =
        -((c - 1) * (∑ j ∈ Finset.range (d - 1), (w j : ℝ) * c ^ (n + j + 1))) -
          (∑ j ∈ Finset.range (d - 1), (w j : ℝ) *
            (3 * (((n + j : ℕ) : ℝ) + 1) + 2)) := by
    calc
      (∑ j ∈ Finset.range (d - 1), (w j : ℝ) *
        (-(c - 1) * c ^ (n + j + 1) -
          (3 * (((n + j : ℕ) : ℝ) + 1) + 2))) =
          ∑ j ∈ Finset.range (d - 1),
            ((w j : ℝ) * (-(c - 1) * c ^ (n + j + 1)) -
              (w j : ℝ) * (3 * (((n + j : ℕ) : ℝ) + 1) + 2)) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        ring
      _ = (∑ j ∈ Finset.range (d - 1), (w j : ℝ) * (-(c - 1) * c ^ (n + j + 1))) -
          (∑ j ∈ Finset.range (d - 1), (w j : ℝ) *
            (3 * (((n + j : ℕ) : ℝ) + 1) + 2)) := by
        rw [Finset.sum_sub_distrib]
      _ = -((c - 1) * (∑ j ∈ Finset.range (d - 1), (w j : ℝ) * c ^ (n + j + 1))) -
          (∑ j ∈ Finset.range (d - 1), (w j : ℝ) *
            (3 * (((n + j : ℕ) : ℝ) + 1) + 2)) := by
        have hfirst :
            (∑ j ∈ Finset.range (d - 1), (w j : ℝ) * (-(c - 1) * c ^ (n + j + 1))) =
              -((c - 1) * (∑ j ∈ Finset.range (d - 1), (w j : ℝ) * c ^ (n + j + 1))) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl ?_
          intro j hj
          ring
        rw [hfirst]
  let Lin : ℕ → ℝ := fun j => 3 * (((n + j : ℕ) : ℝ) + 1) + 2
  let LastLin : ℝ := 2 * (((n + d : ℕ) : ℝ)) + 2
  have hlin_bound : ∀ j ∈ Finset.range (d - 1), Lin j ≤ Dconst * ((n : ℝ) + 1) := by
    intro j hj
    have hjlt : j < d - 1 := Finset.mem_range.mp hj
    have hjle : (j : ℝ) + 1 ≤ (d : ℝ) := by
      have : j + 1 ≤ d := by omega
      exact_mod_cast this
    have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
    have hcast : ((n + j : ℕ) : ℝ) = (n : ℝ) + (j : ℝ) := by norm_num
    dsimp [Lin, Dconst]
    rw [hcast]
    nlinarith
  have hlast_bound : LastLin ≤ Dconst * ((n : ℝ) + 1) := by
    have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
    have hd_nonneg : 0 ≤ (d : ℝ) := by positivity
    have hcast : ((n + d : ℕ) : ℝ) = (n : ℝ) + (d : ℝ) := by norm_num
    dsimp [LastLin, Dconst]
    rw [hcast]
    nlinarith
  have hsum_error_bound :
      (∑ j ∈ Finset.range (d - 1), (w j : ℝ) * Lin j) ≤
        (∑ j ∈ Finset.range (d - 1), (w j : ℝ)) * (Dconst * ((n : ℝ) + 1)) := by
    calc
      (∑ j ∈ Finset.range (d - 1), (w j : ℝ) * Lin j) ≤
          ∑ j ∈ Finset.range (d - 1), (w j : ℝ) * (Dconst * ((n : ℝ) + 1)) := by
        refine Finset.sum_le_sum ?_
        intro j hj
        exact mul_le_mul_of_nonneg_left (hlin_bound j hj) (Nat.cast_nonneg _)
      _ = (∑ j ∈ Finset.range (d - 1), (w j : ℝ)) * (Dconst * ((n : ℝ) + 1)) := by
        rw [Finset.sum_mul]
  have hlast_error_bound :
      (w (d - 1) : ℝ) * LastLin ≤ (w (d - 1) : ℝ) * (Dconst * ((n : ℝ) + 1)) := by
    exact mul_le_mul_of_nonneg_left hlast_bound (Nat.cast_nonneg _)
  have herror_bound :
      (∑ j ∈ Finset.range (d - 1), (w j : ℝ) * Lin j) +
        (w (d - 1) : ℝ) * LastLin ≤ Bconst * ((n : ℝ) + 1) := by
    dsimp [Bconst, Werr]
    nlinarith [hsum_error_bound, hlast_error_bound]
  have hn_ge_B : Bconst + 2 ≤ (n : ℝ) := by
    exact le_trans hN (by exact_mod_cast hn)
  have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
  have hquad : Bconst * ((n : ℝ) + 1) + (n : ℝ) ≤ ((n : ℝ)) ^ 2 := by
    have hmul : (n : ℝ) * (Bconst + 2) ≤ (n : ℝ) * (n : ℝ) := by
      exact mul_le_mul_of_nonneg_left hn_ge_B hn_nonneg
    nlinarith
  have hpoly_ge :
      (n : ℝ) ≤ (((n + d : ℕ) : ℝ)) ^ 2 -
        ((∑ j ∈ Finset.range (d - 1), (w j : ℝ) * Lin j) +
          (w (d - 1) : ℝ) * LastLin) := by
    have hnd_sq : ((n : ℝ)) ^ 2 ≤ (((n + d : ℕ) : ℝ)) ^ 2 := by
      have hnd : (n : ℝ) ≤ ((n + d : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right n d
      exact (sq_le_sq₀ (by positivity) (by positivity)).2 hnd
    nlinarith
  dsimp [Lin, LastLin] at hpoly_ge
  rw [hsum_decomp]
  nlinarith [hsplit, hpoly_ge]

@[blueprint "lem:floor-construction-weighted-scaled-product-eq"
  (statement := /-- A finite product of weighted factors $(A C^{P_j})^{w_j}$ equals $A^{\sum w_j}C^{\sum w_jP_j}$. -/)
  (proof := /-- Apply \cref{lem:floor-construction-mul-rpow-nat} to each factor, split the product of products, combine the powers of $A$ by the natural-power sum rule, and combine the real powers of $C$ by the finite-sum real-power rule. -/)
  (title := /-- Combine weighted scaled real-power products -/)
  (latexEnv := "lemma")]
lemma floor_construction_weighted_scaled_product_eq (A C : ℝ)
    (hCpos : 0 < C)
    (s : Finset ℕ)
    (w : ℕ → ℕ)
    (P : ℕ → ℝ) :
    (∏ j ∈ s, (A * C ^ P j) ^ w j) =
      A ^ (∑ j ∈ s, w j) * C ^ (∑ j ∈ s, (w j : ℝ) * P j) := by
  calc
    (∏ j ∈ s, (A * C ^ P j) ^ w j) =
        ∏ j ∈ s, (A ^ w j * C ^ ((w j : ℝ) * P j)) := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      rw [floor_construction_mul_rpow_nat A C hCpos]
    _ = (∏ j ∈ s, A ^ w j) * (∏ j ∈ s, C ^ ((w j : ℝ) * P j)) := by
      rw [Finset.prod_mul_distrib]
    _ = A ^ (∑ j ∈ s, w j) * C ^ (∑ j ∈ s, (w j : ℝ) * P j) := by
      rw [Finset.prod_pow_eq_pow_sum, ← Real.rpow_sum_of_pos hCpos]

@[blueprint "lem:floor-construction-limit-condition"
  (statement := /-- Let $d$ be a positive natural number, let $w:\mathbb N\to\mathbb N$ satisfy $w_{d-1}\ge1$, and let $C,c\in\mathbb R$ satisfy $C>1$, $c>1$, and the construction root equation $(c-1)\sum_{j=0}^{d-1}w_jc^j-c^{d-1}=0$. Then the floor-defined lower and upper construction endpoints satisfy the construction-limit condition for $d$ and $w$. -/)
  (proof := /-- The simplified ratio lower bounds \cref{lem:floor-construction-beta-gamma-ratio-simplified-lower, lem:floor-construction-beta-beta-ratio-simplified-lower}, the final endpoint lower bound \cref{lem:floor-construction-lower-exact-bound}, and the product identities \cref{lem:floor-construction-weighted-scaled-product-eq, lem:floor-construction-mul-rpow-nat} bound the expression in \cref{def:construction-limit-condition} below by a positive constant times $C^{E_n}$. The exponent estimate \cref{lem:floor-construction-limit-exponent-eventually-ge} gives $E_n\ge n$ eventually, and since $C>1$ this lower bound tends to $+\infty$. Monotonicity of convergence to $+\infty$ proves the construction-limit condition. -/)
  (title := /-- Floor endpoints satisfy the construction-limit condition -/)
  (latexEnv := "lemma")]
lemma floor_construction_limit_condition (d : ℕ) (w : ℕ → ℕ) (c C : ℝ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hC : 1 < C)
    (hc : 1 < c)
    (hroot : construction_root_polynomial_value d w c = 0) :
    construction_limit_condition d w (lower_construction_bound C c) (upper_construction_bound C c) := by
  unfold construction_limit_condition
  let A : ℝ := 1 - C⁻¹
  let W : ℕ := (∑ j ∈ Finset.range (d - 1), w j) + w (d - 1) + 1
  have hApos : 0 < A := by
    dsimp [A]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hC)
  have hCpos : 0 < C := zero_lt_one.trans hC
  have hKpos : 0 < A ^ W := pow_pos hApos W
  have hpow_atTop : Tendsto (fun n : ℕ => C ^ (n : ℝ)) atTop atTop := by
    simpa [Real.rpow_natCast] using (tendsto_pow_atTop_atTop_of_one_lt hC : Tendsto (fun n : ℕ => C ^ n) atTop atTop)
  have hscaled_atTop : Tendsto (fun n : ℕ => A ^ W * C ^ (n : ℝ)) atTop atTop := by
    exact (Filter.tendsto_const_mul_atTop_of_pos hKpos).2 hpow_atTop
  refine Filter.tendsto_atTop_mono' atTop ?_ hscaled_atTop
  filter_upwards [floor_construction_limit_exponent_eventually_ge d w c hd hroot] with n hnexp
  let P : ℕ → ℝ := fun j =>
    -(c - 1) * c ^ (n + j + 1) - (3 * (((n + j : ℕ) : ℝ) + 1) + 2)
  let Plast : ℝ := -(c - 1) * c ^ (n + d) - (2 * (((n + d : ℕ) : ℝ)) + 2)
  let Pfinal : ℝ := c ^ (n + d) + (((n + d : ℕ) : ℝ)) ^ 2
  let Etot : ℝ := (∑ j ∈ Finset.range (d - 1), (w j : ℝ) * P j) +
    (w (d - 1) : ℝ) * Plast + Pfinal
  have hEtot_ge : (n : ℝ) ≤ Etot := by
    simpa [Etot, P, Plast, Pfinal, add_assoc] using hnexp
  have hprod_lower :
      (∏ j ∈ Finset.range (d - 1), (A * C ^ P j) ^ w j) ≤
        ∏ j ∈ Finset.range (d - 1),
          (((lower_construction_bound C c (n + j) : ℝ) /
            (upper_construction_bound C c (n + j + 1) : ℝ)) ^ w j) := by
    refine Finset.prod_le_prod ?_ ?_
    · intro j hj
      exact pow_nonneg (mul_nonneg hApos.le (Real.rpow_pos_of_pos hCpos _).le) _
    · intro j hj
      have hr := floor_construction_beta_gamma_ratio_simplified_lower c C hC hc n j
      exact pow_le_pow_left₀ (mul_nonneg hApos.le (Real.rpow_pos_of_pos hCpos _).le)
        (by simpa [A, P] using hr) (w j)
  have hlast_lower :
      (A * C ^ Plast) ^ w (d - 1) ≤
        (((lower_construction_bound C c (n + d - 1) : ℝ) /
          (lower_construction_bound C c (n + d) : ℝ)) ^ w (d - 1)) := by
    have hr := floor_construction_beta_beta_ratio_simplified_lower c C hC hc n d hd
    exact pow_le_pow_left₀ (mul_nonneg hApos.le (Real.rpow_pos_of_pos hCpos _).le)
      (by simpa [A, Plast] using hr) (w (d - 1))
  have hfinal_lower : A * C ^ Pfinal ≤ (lower_construction_bound C c (n + d - 1) : ℝ) := by
    have hraw := floor_construction_lower_exact_bound c C hC hc (n + d - 1)
    have hnd1 : n + d - 1 + 1 = n + d := by omega
    have hcast_prev : (((n + d - 1 : ℕ) : ℝ) + 1) = ((n + d : ℕ) : ℝ) := by
      exact_mod_cast hnd1
    simpa [A, Pfinal, hnd1, hcast_prev] using hraw
  have hprod_eval := floor_construction_weighted_scaled_product_eq A C hCpos (Finset.range (d - 1)) w P
  have hlast_eval := floor_construction_mul_rpow_nat A C hCpos (w (d - 1)) Plast
  have hlower_eval :
      (∏ j ∈ Finset.range (d - 1), (A * C ^ P j) ^ w j) *
          (A * C ^ Plast) ^ w (d - 1) * (A * C ^ Pfinal) =
        A ^ W * C ^ Etot := by
    rw [hprod_eval, hlast_eval]
    dsimp [W, Etot]
    have hAcombine :
        A ^ (∑ j ∈ Finset.range (d - 1), w j) * A ^ w (d - 1) * A =
          A ^ ((∑ j ∈ Finset.range (d - 1), w j) + w (d - 1) + 1) := by
      rw [← pow_add]
      exact (pow_succ A ((∑ j ∈ Finset.range (d - 1), w j) + w (d - 1))).symm
    have hCcombine :
        C ^ (∑ j ∈ Finset.range (d - 1), (w j : ℝ) * P j) *
            C ^ ((w (d - 1) : ℝ) * Plast) * C ^ Pfinal =
          C ^ ((∑ j ∈ Finset.range (d - 1), (w j : ℝ) * P j) +
            (w (d - 1) : ℝ) * Plast + Pfinal) := by
      rw [← Real.rpow_add hCpos, ← Real.rpow_add hCpos]
    calc
      (A ^ (∑ j ∈ Finset.range (d - 1), w j) *
          C ^ (∑ j ∈ Finset.range (d - 1), (w j : ℝ) * P j)) *
          (A ^ w (d - 1) * C ^ ((w (d - 1) : ℝ) * Plast)) *
          (A * C ^ Pfinal) =
          (A ^ (∑ j ∈ Finset.range (d - 1), w j) * A ^ w (d - 1) * A) *
            (C ^ (∑ j ∈ Finset.range (d - 1), (w j : ℝ) * P j) *
              C ^ ((w (d - 1) : ℝ) * Plast) * C ^ Pfinal) := by
        ring
      _ = A ^ ((∑ j ∈ Finset.range (d - 1), w j) + w (d - 1) + 1) *
          C ^ ((∑ j ∈ Finset.range (d - 1), (w j : ℝ) * P j) +
            (w (d - 1) : ℝ) * Plast + Pfinal) := by
        rw [hAcombine, hCcombine]
  have hscaled_le_lower :
      A ^ W * C ^ (n : ℝ) ≤
        (∏ j ∈ Finset.range (d - 1), (A * C ^ P j) ^ w j) *
          (A * C ^ Plast) ^ w (d - 1) * (A * C ^ Pfinal) := by
    rw [hlower_eval]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hC.le hEtot_ge) hKpos.le
  calc
    A ^ W * C ^ (n : ℝ) ≤
        (∏ j ∈ Finset.range (d - 1), (A * C ^ P j) ^ w j) *
          (A * C ^ Plast) ^ w (d - 1) * (A * C ^ Pfinal) := hscaled_le_lower
    _ ≤ (∏ j ∈ Finset.range (d - 1),
          (((lower_construction_bound C c (n + j) : ℝ) /
            (upper_construction_bound C c (n + j + 1) : ℝ)) ^ w j)) *
        (((lower_construction_bound C c (n + d - 1) : ℝ) /
          (lower_construction_bound C c (n + d) : ℝ)) ^ w (d - 1)) *
        (lower_construction_bound C c (n + d - 1) : ℝ) := by
      have hleft_last_nonneg : 0 ≤ (A * C ^ Plast) ^ w (d - 1) := by
        exact pow_nonneg (mul_nonneg hApos.le (Real.rpow_pos_of_pos hCpos _).le) _
      have hright_prod_nonneg :
          0 ≤ ∏ j ∈ Finset.range (d - 1),
            (((lower_construction_bound C c (n + j) : ℝ) /
              (upper_construction_bound C c (n + j + 1) : ℝ)) ^ w j) := by
        refine Finset.prod_nonneg ?_
        intro j hj
        exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
      have hleft_final_nonneg : 0 ≤ A * C ^ Pfinal := by
        exact mul_nonneg hApos.le (Real.rpow_pos_of_pos hCpos _).le
      have hright_pair_nonneg :
          0 ≤ (∏ j ∈ Finset.range (d - 1),
            (((lower_construction_bound C c (n + j) : ℝ) /
              (upper_construction_bound C c (n + j + 1) : ℝ)) ^ w j)) *
            (((lower_construction_bound C c (n + d - 1) : ℝ) /
              (lower_construction_bound C c (n + d) : ℝ)) ^ w (d - 1)) := by
        exact mul_nonneg hright_prod_nonneg
          (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
      have hpair :
          (∏ j ∈ Finset.range (d - 1), (A * C ^ P j) ^ w j) *
              (A * C ^ Plast) ^ w (d - 1) ≤
            (∏ j ∈ Finset.range (d - 1),
              (((lower_construction_bound C c (n + j) : ℝ) /
                (upper_construction_bound C c (n + j + 1) : ℝ)) ^ w j)) *
              (((lower_construction_bound C c (n + d - 1) : ℝ) /
                (lower_construction_bound C c (n + d) : ℝ)) ^ w (d - 1)) := by
        exact mul_le_mul hprod_lower hlast_lower hleft_last_nonneg hright_prod_nonneg
      exact mul_le_mul hpair hfinal_lower hleft_final_nonneg hright_pair_nonneg

@[blueprint "lem:floor-construction-bounds"
  (statement := /-- Let $d$ be a positive natural number, let $w:\mathbb N\to\mathbb N$ satisfy $w_{d-1}\ge 1$, and let $C,c\in\mathbb R$ satisfy $C>1$, $c>1$, and $(c-1)\sum_{j=0}^{d-1}w_jc^j-c^{d-1}=0$. Then the floor-defined sequences $\beta_n=\lfloor C^{c^{n+1}+(n+1)^2+1}\rfloor$ and $\gamma_n=\lfloor C^{c^{n+1}+(n+1)^2+(n+1)}\rfloor$ satisfy the construction bounds for $d$ and $w$. -/)
  (proof := /-- By \cref{lem:floor-construction-bounds-without-limit}, the positivity, monotonicity, pointwise containment, reciprocal summability, and vanishing endpoint-ratio components of the construction bounds hold. By \cref{lem:floor-construction-limit-condition}, the remaining construction-limit condition of \cref{def:construction-limit-condition} also holds. Combining these two results gives all components of \cref{def:construction-bounds}. -/)
  (title := /-- Floor endpoints satisfy the construction hypotheses -/)
  (latexEnv := "lemma")]
lemma floor_construction_bounds (d : ℕ) (w : ℕ → ℕ) (c C : ℝ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hC : 1 < C)
    (hc : 1 < c)
    (hroot : construction_root_polynomial_value d w c = 0) :
    construction_bounds d w (lower_construction_bound C c) (upper_construction_bound C c) := by
  rcases floor_construction_bounds_without_limit d w c C hd hwlast hC hc with
    ⟨hd', hwlast', hlower_pos, hupper_pos, hlower_mono, hupper_mono, hlower_upper,
      hsummable, hratio⟩
  exact ⟨hd', hwlast', hlower_pos, hupper_pos, hlower_mono, hupper_mono, hlower_upper,
    hsummable, hratio, floor_construction_limit_condition d w c C hd hwlast hC hc hroot⟩

@[blueprint "lem:admissible-floor-sequence-growth"
  (statement := /-- Let $C,c\in\mathbb R$ satisfy $C>1$ and $c>1$, and let $a:\mathbb N\to\mathbb N$. If, for every $n\in\mathbb N$,
  \[
    \lfloor C^{c^{n+1}+(n+1)^2+1}\rfloor\le a_n\le
    \lfloor C^{c^{n+1}+(n+1)^2+(n+1)}\rfloor,
  \]
  then $a_n^{1/c^n}$ tends to $C^c$ as $n\to\infty$. -/)
  (proof := /-- Since $c>1$, the polynomial--exponential comparison gives
  $((n+1)^2)/c^n\to0$ and $(n+1)/c^n\to0$. Hence the lower exponent
  $(c^{n+1}+(n+1)^2)/c^n$ and the upper exponent
  $(c^{n+1}+(n+1)^2+(n+1))/c^n$ both tend to $c$. Continuity of
  $x\mapsto C^x$ gives convergence of the corresponding $C$-power endpoints to
  $C^c$, while $(1-C^{-1})^{1/c^n}\to1$. By
  \cref{lem:floor-construction-lower-exact-bound}, the lower floor endpoint is
  bounded below by $(1-C^{-1})C^{c^{n+1}+(n+1)^2}$, and by
  \cref{lem:floor-construction-upper-upper-rpow-bound}, the upper floor endpoint
  is bounded above by $C^{c^{n+1}+(n+1)^2+(n+1)}$. The admissible-box hypothesis
  places $a_n$ between these two floor endpoints, so monotonicity of real powers
  with exponent $1/c^n$ squeezes $a_n^{1/c^n}$ between two sequences tending to
  $C^c$. -/)
  (title := /-- Growth of admissible floor sequences -/)
  (latexEnv := "lemma")]
lemma admissible_floor_sequence_growth (c C : ℝ) (a : ℕ → ℕ)
    (hC : 1 < C)
    (hc : 1 < c)
    (ha : admissible_box (lower_construction_bound C c) (upper_construction_bound C c) a) :
    tends_to_finite_at_root a c (C ^ c) := by
  unfold tends_to_finite_at_root
  have hquad : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 / c ^ n) atTop (𝓝 0) := by
    have h2 := tendsto_pow_const_div_const_pow_of_one_lt 2 hc
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hc
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 hc
    have hsum : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / c ^ n +
        (2 * ((n : ℝ) ^ 1 / c ^ n) + (n : ℝ) ^ 0 / c ^ n)) atTop (𝓝 0) := by
      simpa using h2.add ((h1.const_mul 2).add h0)
    convert hsum using 1
    ext n
    field_simp [pow_two]
    ring
  have hlin : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / c ^ n) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hc
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 hc
    have hsum : Tendsto (fun n : ℕ => (n : ℝ) ^ 1 / c ^ n +
        (n : ℝ) ^ 0 / c ^ n) atTop (𝓝 0) := by
      simpa using h1.add h0
    convert hsum using 1
    ext n
    field_simp
  have hcpos : 0 < c := zero_lt_one.trans hc
  have hlower_exp_tend : Tendsto
      (fun n : ℕ => (c ^ (n + 1) + ((n : ℝ) + 1) ^ 2) * (1 / c ^ n))
      atTop (𝓝 c) := by
    have hsum := (tendsto_const_nhds.add hquad : Tendsto
      (fun n : ℕ => c + ((n : ℝ) + 1) ^ 2 / c ^ n) atTop (𝓝 (c + 0)))
    convert hsum using 1
    · ext n
      have hcpow_ne : c ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hcpos)
      field_simp [pow_succ, hcpow_ne]
      ring_nf
    · ring_nf
  have hupper_exp_tend : Tendsto
      (fun n : ℕ =>
        (c ^ (n + 1) + ((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) * (1 / c ^ n))
      atTop (𝓝 c) := by
    have hsum := (tendsto_const_nhds.add (hquad.add hlin) : Tendsto
      (fun n : ℕ => c + (((n : ℝ) + 1) ^ 2 / c ^ n + ((n : ℝ) + 1) / c ^ n))
      atTop (𝓝 (c + (0 + 0))))
    convert hsum using 1
    · ext n
      have hcpow_ne : c ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hcpos)
      field_simp [pow_succ, hcpow_ne]
      ring_nf
    · ring_nf
  let A : ℝ := 1 - C⁻¹
  have hCpos : 0 < C := zero_lt_one.trans hC
  have hApos : 0 < A := by
    dsimp [A]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hC)
  have hsmall_exp : Tendsto (fun n : ℕ => (1 : ℝ) / c ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 0 hc)
  have hAroot_tend : Tendsto (fun n : ℕ => A ^ ((1 : ℝ) / c ^ n)) atTop (𝓝 1) := by
    simpa using (Real.continuousAt_const_rpow (ne_of_gt hApos)).tendsto.comp hsmall_exp
  have hC_lower_tend : Tendsto
      (fun n : ℕ => C ^ ((c ^ (n + 1) + ((n : ℝ) + 1) ^ 2) * (1 / c ^ n)))
      atTop (𝓝 (C ^ c)) := by
    simpa using (Real.continuousAt_const_rpow (ne_of_gt hCpos)).tendsto.comp hlower_exp_tend
  have hlower_tend : Tendsto
      (fun n : ℕ =>
        (A * C ^ (c ^ (n + 1) + ((n : ℝ) + 1) ^ 2)) ^ ((1 : ℝ) / c ^ n))
      atTop (𝓝 (C ^ c)) := by
    have hprod := hAroot_tend.mul hC_lower_tend
    convert hprod using 1
    · ext n
      rw [Real.mul_rpow hApos.le (Real.rpow_pos_of_pos hCpos _).le]
      rw [← Real.rpow_mul hCpos.le]
    · ring_nf
  have hupper_tend : Tendsto
      (fun n : ℕ =>
        (C ^ (c ^ (n + 1) + ((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1))) ^
          ((1 : ℝ) / c ^ n))
      atTop (𝓝 (C ^ c)) := by
    have hpow := (Real.continuousAt_const_rpow (ne_of_gt hCpos)).tendsto.comp hupper_exp_tend
    convert hpow using 1
    ext n
    rw [← Real.rpow_mul hCpos.le]
    rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tend hupper_tend ?_ ?_
  · exact Filter.Eventually.of_forall fun n => by
      have hexp_nonneg : 0 ≤ (1 : ℝ) / c ^ n := one_div_nonneg.mpr (pow_nonneg hcpos.le n)
      have hbase_nonneg :
          0 ≤ A * C ^ (c ^ (n + 1) + ((n : ℝ) + 1) ^ 2) := by
        exact mul_nonneg hApos.le (Real.rpow_pos_of_pos hCpos _).le
      have hfloor := floor_construction_lower_exact_bound c C hC hc n
      have hbox : lower_construction_bound C c n ≤ a n := (ha n).1
      have hle : A * C ^ (c ^ (n + 1) + ((n : ℝ) + 1) ^ 2) ≤ (a n : ℝ) := by
        calc
          A * C ^ (c ^ (n + 1) + ((n : ℝ) + 1) ^ 2) ≤
              (lower_construction_bound C c n : ℝ) := by
            simpa [A] using hfloor
          _ ≤ (a n : ℝ) := by exact_mod_cast hbox
      exact Real.rpow_le_rpow hbase_nonneg hle hexp_nonneg
  · exact Filter.Eventually.of_forall fun n => by
      have hexp_nonneg : 0 ≤ (1 : ℝ) / c ^ n := one_div_nonneg.mpr (pow_nonneg hcpos.le n)
      have hfloor := floor_construction_upper_upper_rpow_bound c C hC hc n
      have hbox : a n ≤ upper_construction_bound C c n := (ha n).2
      have hle : (a n : ℝ) ≤
          C ^ (c ^ (n + 1) + ((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) := by
        calc
          (a n : ℝ) ≤ (upper_construction_bound C c n : ℝ) := by exact_mod_cast hbox
          _ ≤ C ^ (c ^ (n + 1) + ((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) := hfloor
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hle hexp_nonneg

@[blueprint "lem:finite-prefix-strictification-preserves-sum-and-growth"
  (statement := /-- Let $d$ be a positive natural number, let $w:\mathbb N\to\mathbb N$ satisfy $w_{d-1}\ge 1$, let $c,C\in\mathbb R$ satisfy $c>1$ and $C>1$, and let $a:\mathbb N\to\mathbb N$ be positive. If $a_n^{1/c^n}$ tends to $C$, the weighted all-numerator-one series $\sum_{n\ge 0}1/\prod_{j=0}^{d-1}a_{n+j}^{w_j}$ is rational, and $a_n<a_{n+1}$ eventually, then there exists a positive strictly increasing sequence $a':\mathbb N\to\mathbb N$ that agrees with $a$ eventually, has the same root-scale limit $C$ at scale $c$, and has rational weighted all-numerator-one series. -/)
  (proof := /-- Choose a real number $\theta$ with $1<\theta<C$. By the limit in \cref{def:tends-to-finite-at-root}, the inequalities $\theta\le a_n^{1/c^n}$ hold eventually; since $c>1$ and $\theta>1$, standard exponential-polynomial comparison shows that $n+1\le a_n$ eventually. Choose an index $N$ after which $a_n<a_{n+1}$ holds and with $N+1\le a_N$. Define $a'_n=n+1$ for $n<N$ and $a'_n=a_n$ for $n\ge N$. Then \cref{def:positive-nat-seq} gives positivity, the adjacent inequalities give strict monotonicity, and the definition gives eventual agreement with $a$. Eventual agreement preserves the root-scale limit in \cref{def:tends-to-finite-at-root}. For the weighted sum, \cref{def:weighted-series-sum, def:weighted-reciprocal-term, def:weighted-window-product} show that the two summand sequences agree from $N$ onward. If the original summand sequence is summable, splitting both sums at $N$ leaves the same tail and two finite rational prefix sums, so rationality is preserved. If it is not summable, eventual equality gives nonsummability of the modified summand sequence as well, and both infinite sums are zero, hence rational. -/)
  (title := /-- Strictification by finite-prefix modification -/)
  (latexEnv := "lemma")]
lemma finite_prefix_strictification_preserves_sum_and_growth (d : ℕ) (w : ℕ → ℕ)
    (c C : ℝ) (a : ℕ → ℕ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hc : 1 < c)
    (hC : 1 < C)
    (ha_pos : positive_nat_seq a)
    (hgrowth : tends_to_finite_at_root a c C)
    (hrat : ∃ q : ℚ, weighted_series_sum d w a (fun _ => 1) = q)
    (heventual_strict : Filter.Eventually (fun n : ℕ => a n < a (n + 1)) atTop) :
    ∃ a' : ℕ → ℕ, positive_nat_seq a' ∧ StrictMono a' ∧
      Filter.Eventually (fun n : ℕ => a' n = a n) atTop ∧
      tends_to_finite_at_root a' c C ∧
      ∃ q : ℚ, weighted_series_sum d w a' (fun _ => 1) = q := by
  classical
  have hlarge_eventually : ∀ᶠ n : ℕ in atTop, n + 1 ≤ a n := by
    let θ : ℝ := (C + 1) / 2
    have hθ_gt : 1 < θ := by
      dsimp [θ]
      linarith
    have hθ_pos : 0 < θ := lt_trans zero_lt_one hθ_gt
    have hθ_lt_C : θ < C := by
      dsimp [θ]
      linarith
    have hc_pos : 0 < c := lt_trans zero_lt_one hc
    have hroot_lower : ∀ᶠ n : ℕ in atTop,
        θ ≤ ((a n : ℝ) ^ ((1 : ℝ) / (c ^ n))) := by
      unfold tends_to_finite_at_root at hgrowth
      have hmem : Set.Ioi θ ∈ 𝓝 C := isOpen_Ioi.mem_nhds hθ_lt_C
      filter_upwards [hgrowth hmem] with n hn
      exact le_of_lt hn
    have htheta_small : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 4 / θ ^ n ≤ 1 :=
      (tendsto_pow_const_div_const_pow_of_one_lt 4 hθ_gt).eventually_le_const zero_lt_one
    have htheta_poly : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) ^ 2 ≤ θ ^ n := by
      filter_upwards [htheta_small, eventually_ge_atTop 2] with n hn_small hn_ge
      have hden_pos : 0 < θ ^ n := pow_pos hθ_pos n
      have hn_four_le : (n : ℝ) ^ 4 ≤ θ ^ n := by
        rw [div_le_iff₀ hden_pos] at hn_small
        simpa using hn_small
      have hn_ge_real : (2 : ℝ) ≤ n := by exact_mod_cast hn_ge
      have hshift : ((n : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ 4 := by
        nlinarith [sq_nonneg ((n : ℝ) - 2), sq_nonneg ((n : ℝ) + 1), sq_nonneg (n : ℝ)]
      exact hshift.trans hn_four_le
    have hc_small : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 4 / c ^ n ≤ 1 :=
      (tendsto_pow_const_div_const_pow_of_one_lt 4 hc).eventually_le_const zero_lt_one
    have hc_poly : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ c ^ n := by
      filter_upwards [hc_small, eventually_ge_atTop 2] with n hn_small hn_ge
      have hden_pos : 0 < c ^ n := pow_pos hc_pos n
      have hn_four_le : (n : ℝ) ^ 4 ≤ c ^ n := by
        rw [div_le_iff₀ hden_pos] at hn_small
        simpa using hn_small
      have hn_ge_real : (2 : ℝ) ≤ n := by exact_mod_cast hn_ge
      have hshift : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
        nlinarith [sq_nonneg ((n : ℝ) - 1), sq_nonneg (n : ℝ)]
      exact hshift.trans hn_four_le
    filter_upwards [htheta_poly, hc_poly, hroot_lower] with n hn_theta hn_c hn_root
    have hn_succ_le_sq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
      nlinarith [sq_nonneg (n : ℝ)]
    have hn_succ_le_theta : (n : ℝ) + 1 ≤ θ ^ n := hn_succ_le_sq.trans hn_theta
    have htheta_nat_le_theta_c : θ ^ n ≤ θ ^ (c ^ n) := by
      calc
        θ ^ n = θ ^ (n : ℝ) := by simp
        _ ≤ θ ^ (c ^ n) := Real.rpow_le_rpow_of_exponent_le hθ_gt.le hn_c
    have hc_pow_pos : 0 < c ^ n := pow_pos hc_pos n
    have ha_nonneg : 0 ≤ (a n : ℝ) := by positivity
    have hroot_nonneg : 0 ≤ (a n : ℝ) ^ ((1 : ℝ) / (c ^ n)) :=
      Real.rpow_nonneg ha_nonneg _
    have htheta_c_le_a : θ ^ (c ^ n) ≤ (a n : ℝ) := by
      have hraised : θ ^ (c ^ n) ≤
          ((a n : ℝ) ^ ((1 : ℝ) / (c ^ n))) ^ (c ^ n) :=
        (Real.rpow_le_rpow_iff hθ_pos.le hroot_nonneg hc_pow_pos).2 hn_root
      have hsimp : ((a n : ℝ) ^ ((1 : ℝ) / (c ^ n))) ^ (c ^ n) = (a n : ℝ) := by
        rw [one_div]
        exact Real.rpow_inv_rpow ha_nonneg (ne_of_gt hc_pow_pos)
      exact hraised.trans_eq hsimp
    have hreal : ((n + 1 : ℕ) : ℝ) ≤ (a n : ℝ) := by
      simpa using hn_succ_le_theta.trans (htheta_nat_le_theta_c.trans htheta_c_le_a)
    exact_mod_cast hreal
  obtain ⟨Ns, hNs⟩ := Filter.eventually_atTop.mp heventual_strict
  obtain ⟨Nl, hNl⟩ := Filter.eventually_atTop.mp hlarge_eventually
  let N : ℕ := max Ns Nl
  have hstrict_tail : ∀ n : ℕ, N ≤ n → a n < a (n + 1) := by
    intro n hn
    exact hNs n ((Nat.le_max_left Ns Nl).trans hn)
  have hlarge_N : N + 1 ≤ a N := hNl N (Nat.le_max_right Ns Nl)
  let a' : ℕ → ℕ := fun n => if n < N then n + 1 else a n
  have ha'_pos : positive_nat_seq a' := by
    intro n
    by_cases hn : n < N
    · simp [a', hn]
    · simp [a', hn, ha_pos n]
  have ha'_step : ∀ n : ℕ, a' n < a' (n + 1) := by
    intro n
    by_cases hsucc_lt : n + 1 < N
    · have hn_lt : n < N := Nat.lt_trans (Nat.lt_succ_self n) hsucc_lt
      simp [a', hn_lt, hsucc_lt]
    · have hsucc_ge : N ≤ n + 1 := Nat.le_of_not_gt hsucc_lt
      by_cases hn_ge : N ≤ n
      · have hn_not_lt : ¬ n < N := not_lt_of_ge hn_ge
        simp [a', hn_not_lt, hsucc_lt, hstrict_tail n hn_ge]
      · have hn_lt : n < N := Nat.lt_of_not_ge hn_ge
        have hboundary : n + 1 = N := by omega
        have hsucc_not_lt : ¬ n + 1 < N := hsucc_lt
        have hn_succ_lt_aN : n + 1 < a N := by
          rw [hboundary]
          exact Nat.lt_of_succ_le hlarge_N
        simpa [a', hn_lt, hsucc_not_lt, hboundary] using hn_succ_lt_aN
  have ha'_strict : StrictMono a' := strictMono_nat_of_lt_succ ha'_step
  have heq_tail : Filter.Eventually (fun n : ℕ => a' n = a n) atTop := by
    exact Filter.eventually_atTop.2 ⟨N, by
      intro n hn
      simp [a', not_lt_of_ge hn]⟩
  have hgrowth' : tends_to_finite_at_root a' c C := by
    unfold tends_to_finite_at_root at hgrowth ⊢
    have hroot_eq : (fun n : ℕ => ((a n : ℝ) ^ ((1 : ℝ) / (c ^ n)))) =ᶠ[atTop]
        (fun n : ℕ => ((a' n : ℝ) ^ ((1 : ℝ) / (c ^ n)))) := by
      filter_upwards [heq_tail] with n hn
      rw [hn]
    exact hgrowth.congr' hroot_eq
  have hterm_tail : (fun n : ℕ => weighted_reciprocal_term d w a (fun _ => 1) n) =ᶠ[atTop]
      (fun n : ℕ => weighted_reciprocal_term d w a' (fun _ => 1) n) := by
    refine Filter.eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    have hprod : weighted_window_product d w a' n = weighted_window_product d w a n := by
      unfold weighted_window_product
      apply Finset.prod_congr rfl
      intro j hj
      have hidx : N ≤ n + j := hn.trans (Nat.le_add_right n j)
      simp [a', not_lt_of_ge hidx]
    simp [weighted_reciprocal_term, hprod]
  have hrat' : ∃ q : ℚ, weighted_series_sum d w a' (fun _ => 1) = q := by
    let f : ℕ → ℝ := fun n => weighted_reciprocal_term d w a (fun _ => 1) n
    let g : ℕ → ℝ := fun n => weighted_reciprocal_term d w a' (fun _ => 1) n
    have hfg : f =ᶠ[atTop] g := hterm_tail
    by_cases hsum_f : Summable f
    · have hsum_g : Summable g := (summable_congr_atTop hfg).1 hsum_f
      rcases hrat with ⟨q, hq⟩
      let qf : ℚ := ∑ n ∈ Finset.range N, (1 : ℚ) / (weighted_window_product d w a n : ℚ)
      let qg : ℚ := ∑ n ∈ Finset.range N, (1 : ℚ) / (weighted_window_product d w a' n : ℚ)
      have hqf : (qf : ℝ) = ∑ n ∈ Finset.range N, f n := by
        simp [qf, f, weighted_reciprocal_term]
      have hqg : (qg : ℝ) = ∑ n ∈ Finset.range N, g n := by
        simp [qg, g, weighted_reciprocal_term]
      have htail_eq' : (∑' k : ℕ, g (k + N)) = ∑' k : ℕ, f (k + N) := by
        apply tsum_congr
        intro k
        have hk : N ≤ k + N := by omega
        have hprod : weighted_window_product d w a' (k + N) =
            weighted_window_product d w a (k + N) := by
          unfold weighted_window_product
          apply Finset.prod_congr rfl
          intro j hj
          have hidx : N ≤ k + N + j := hk.trans (Nat.le_add_right (k + N) j)
          simp [a', not_lt_of_ge hidx]
        simp [f, g, weighted_reciprocal_term, hprod]
      have hsplit_f := hsum_f.sum_add_tsum_nat_add N
      have hsplit_g := hsum_g.sum_add_tsum_nat_add N
      refine ⟨q + qg - qf, ?_⟩
      unfold weighted_series_sum at hq ⊢
      dsimp [f, g] at hq hsplit_f hsplit_g hqf hqg htail_eq'
      have hsum_relation : (∑' n : ℕ, weighted_reciprocal_term d w a' (fun _ => 1) n) =
          (∑' n : ℕ, weighted_reciprocal_term d w a (fun _ => 1) n) + (qg : ℝ) - qf := by
        linarith [hsplit_f, hsplit_g, hqf, hqg, htail_eq']
      rw [hsum_relation, hq]
      norm_num
    · have hsum_g_not : ¬ Summable g := by
        intro hsum_g
        exact hsum_f ((summable_congr_atTop hfg).2 hsum_g)
      refine ⟨0, ?_⟩
      unfold weighted_series_sum
      simpa [g] using (tsum_eq_zero_of_not_summable hsum_g_not)
  exact ⟨a', ha'_pos, ha'_strict, heq_tail, hgrowth', hrat'⟩

@[blueprint "lem:weighted-rational-construction-floor-endpoints-separate"
  (statement := /-- Let $B,c\in\mathbb R$ satisfy $B>1$ and $c>1$. Then the upper floor endpoint at index $n$ is eventually strictly smaller than the lower floor endpoint at index $n+1$. -/)
  (proof := /-- Put $A=1-B^{-1}$. Since $A>0$ and $B>1$, the sequence $AB^n$ tends to $+\infty$, so eventually $1<AB^n$. For each such $n$, the exponent in the lower endpoint at $n+1$ is at least the exponent in the upper endpoint at $n$ plus $n$. The upper real-power estimate \cref{lem:floor-construction-upper-upper-rpow-bound} and the lower real-power estimate \cref{lem:floor-construction-lower-exact-bound} therefore imply $\gamma_n<\beta_{n+1}$. -/)
  (title := /-- Eventual separation of construction endpoints -/)
  (latexEnv := "lemma")]
lemma weighted_rational_construction_floor_endpoints_separate (c B : ℝ)
    (hB : 1 < B)
    (hc : 1 < c) :
    Filter.Eventually
      (fun n : ℕ => upper_construction_bound B c n < lower_construction_bound B c (n + 1))
      atTop := by
  let A : ℝ := 1 - B⁻¹
  have hBpos : 0 < B := zero_lt_one.trans hB
  have hcpos : 0 < c := zero_lt_one.trans hc
  have hApos : 0 < A := by
    dsimp [A]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hB)
  have hpow_atTop : Tendsto (fun n : ℕ => B ^ (n : ℝ)) atTop atTop := by
    simpa [Real.rpow_natCast] using
      (tendsto_pow_atTop_atTop_of_one_lt hB : Tendsto (fun n : ℕ => B ^ n) atTop atTop)
  have hscaled_atTop : Tendsto (fun n : ℕ => A * B ^ (n : ℝ)) atTop atTop := by
    exact (Filter.tendsto_const_mul_atTop_of_pos hApos).2 hpow_atTop
  filter_upwards [hscaled_atTop.eventually_gt_atTop 1] with n hlarge
  let Eupper : ℝ := c ^ (n + 1) + ((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)
  let Elower : ℝ := c ^ (n + 2) + ((n : ℝ) + (1 + 1)) ^ 2
  have hE : Eupper + (n : ℝ) ≤ Elower := by
    dsimp [Eupper, Elower]
    have hpow : c ^ (n + 2) = c ^ (n + 1) * c := by
      rw [show n + 2 = n + 1 + 1 by omega, pow_succ]
    rw [hpow]
    have hnonneg : 0 ≤ c ^ (n + 1) * (c - 1) := by
      exact mul_nonneg (pow_nonneg hcpos.le _) (sub_nonneg.mpr hc.le)
    nlinarith
  have hupper_bound : (upper_construction_bound B c n : ℝ) ≤ B ^ Eupper := by
    simpa [Eupper] using floor_construction_upper_upper_rpow_bound c B hB hc n
  have hlower_bound : A * B ^ Elower ≤ (lower_construction_bound B c (n + 1) : ℝ) := by
    have h := floor_construction_lower_exact_bound c B hB hc (n + 1)
    simpa [A, Elower, Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] using h
  have hreal : B ^ Eupper < A * B ^ Elower := by
    have hupper_pos : 0 < B ^ Eupper := Real.rpow_pos_of_pos hBpos _
    have hstep : B ^ Eupper < A * (B ^ Eupper * B ^ (n : ℝ)) := by
      calc
        B ^ Eupper = B ^ Eupper * 1 := by ring
        _ < B ^ Eupper * (A * B ^ (n : ℝ)) := by
          exact mul_lt_mul_of_pos_left hlarge hupper_pos
        _ = A * (B ^ Eupper * B ^ (n : ℝ)) := by ring
    have hmono : A * (B ^ Eupper * B ^ (n : ℝ)) ≤ A * B ^ Elower := by
      have hadd : B ^ Eupper * B ^ (n : ℝ) = B ^ (Eupper + (n : ℝ)) := by
        rw [← Real.rpow_add hBpos]
      rw [hadd]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB.le hE) hApos.le
    exact lt_of_lt_of_le hstep hmono
  have hcast : (upper_construction_bound B c n : ℝ) <
      (lower_construction_bound B c (n + 1) : ℝ) := by
    exact lt_of_le_of_lt hupper_bound (lt_of_lt_of_le hreal hlower_bound)
  exact_mod_cast hcast

@[blueprint "lem:weighted-rational-construction-admissible-eventually-strict"
  (statement := /-- Let $B,c\in\mathbb R$ satisfy $B>1$ and $c>1$, and let $a:\mathbb N\to\mathbb N$ lie in the corresponding floor construction box. Then $a_n<a_{n+1}$ for all sufficiently large $n$. -/)
  (proof := /-- By \cref{lem:weighted-rational-construction-floor-endpoints-separate}, eventually $\gamma_n<\beta_{n+1}$. The box inequalities in \cref{def:admissible-box} give $a_n\le\gamma_n$ and $\beta_{n+1}\le a_{n+1}$, so $a_n<a_{n+1}$ eventually. -/)
  (title := /-- Eventual strictness of admissible floor-box sequences -/)
  (latexEnv := "lemma")]
lemma weighted_rational_construction_admissible_eventually_strict (c B : ℝ) (a : ℕ → ℕ)
    (hB : 1 < B)
    (hc : 1 < c)
    (ha : admissible_box (lower_construction_bound B c) (upper_construction_bound B c) a) :
    Filter.Eventually (fun n : ℕ => a n < a (n + 1)) atTop := by
  filter_upwards [weighted_rational_construction_floor_endpoints_separate c B hB hc] with n hsep
  exact lt_of_le_of_lt (ha n).2 (lt_of_lt_of_le hsep (ha (n + 1)).1)

@[blueprint "lem:weighted-rational-construction"
  (statement := /-- Let $d\in\mathbb N$ be positive, let $w:\mathbb N\to\mathbb N$ satisfy $w_{d-1}\ge 1$, and let $c,C\in\mathbb R$ satisfy $c>1$, $C>1$, and
  \[
    (c-1)\sum_{j=0}^{d-1} w_j c^j-c^{d-1}=0.
  \]
  Then there exists a positive strictly increasing sequence $a:\mathbb N\to\mathbb N$ such that $a_n^{1/c^n}\to C$ and
  \[
    \sum_{n\ge 0}\frac{1}{\prod_{j=0}^{d-1}a_{n+j}^{w_j}}
  \]
  is rational. -/)
  (proof := /-- Put $B=C^{1/c}$. Since $C>1$ and $c>1$, one has $B>1$ and $B^c=C$. Apply \cref{lem:floor-construction-bounds} with base $B$ to obtain construction bounds, and then apply \cref{lem:admissible-sums-contain-rational} to obtain an admissible sequence with rational weighted sum. By \cref{lem:admissible-floor-sequence-growth}, every sequence in this shifted floor box has root-scale limit $B^c=C$. The positivity component of \cref{def:construction-bounds} gives positivity of the admissible sequence, and \cref{lem:weighted-rational-construction-admissible-eventually-strict} gives eventual strict increase. Finally \cref{lem:finite-prefix-strictification-preserves-sum-and-growth} changes only a finite initial block, agrees with the admissible sequence eventually, and therefore preserves the limit and rationality while producing a positive strictly increasing sequence. -/)
  (title := /-- Weighted rational construction -/)
  (latexEnv := "lemma")]
lemma weighted_rational_construction (d : ℕ) (w : ℕ → ℕ) (c C : ℝ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hC : 1 < C)
    (hc : 1 < c)
    (hroot : construction_root_polynomial_value d w c = 0) :
    ∃ a : ℕ → ℕ, positive_nat_seq a ∧ StrictMono a ∧
      tends_to_finite_at_root a c C ∧
      ∃ q : ℚ, weighted_series_sum d w a (fun _ => 1) = q := by
  let B : ℝ := C ^ ((1 : ℝ) / c)
  have hCpos : 0 < C := zero_lt_one.trans hC
  have hcpos : 0 < c := zero_lt_one.trans hc
  have hB : 1 < B := by
    dsimp [B]
    exact (Real.one_lt_rpow_iff_of_pos hCpos).2
      (Or.inl ⟨hC, one_div_pos.mpr hcpos⟩)
  have hBpow : B ^ c = C := by
    dsimp [B]
    have hmul : (1 : ℝ) / c * c = 1 := by
      field_simp [ne_of_gt hcpos]
    rw [← Real.rpow_mul hCpos.le, hmul, Real.rpow_one]
  have hbounds : construction_bounds d w (lower_construction_bound B c)
      (upper_construction_bound B c) :=
    floor_construction_bounds d w c B hd hwlast hB hc hroot
  rcases admissible_sums_contain_rational d w (lower_construction_bound B c)
      (upper_construction_bound B c) hbounds with ⟨a, ha, hrat⟩
  have ha_pos : positive_nat_seq a := by
    have hlower_pos : positive_nat_seq (lower_construction_bound B c) := by
      rcases hbounds with ⟨_, _, hlower_pos, _⟩
      exact hlower_pos
    intro n
    exact lt_of_lt_of_le (hlower_pos n) (ha n).1
  have hgrowth : tends_to_finite_at_root a c C := by
    have h := admissible_floor_sequence_growth c B a hB hc ha
    simpa [hBpow] using h
  have heventual_strict : Filter.Eventually (fun n : ℕ => a n < a (n + 1)) atTop :=
    weighted_rational_construction_admissible_eventually_strict c B a hB hc ha
  rcases finite_prefix_strictification_preserves_sum_and_growth d w c C a hd hwlast hc hC
      ha_pos hgrowth hrat heventual_strict with ⟨a', ha'_pos, ha'_strict, _, hgrowth', hrat'⟩
  exact ⟨a', ha'_pos, ha'_strict, hgrowth', hrat'⟩

@[blueprint "lem:largest-positive-construction-root-gt-one"
  (statement := /-- Let $d\ge 1$, let $w:\mathbb N\to\mathbb N$ satisfy $w_{d-1}\ge 1$, and let $c\in\mathbb R$. If $c$ is the largest positive root, in the sense of \cref{def:is-largest-positive-construction-root}, of the construction polynomial $(x-1)\sum_{j=0}^{d-1}w_jx^j-x^{d-1}$, then $1<c$. -/)
  (proof := /-- By \cref{def:is-largest-positive-construction-root}, the number $c$ is a positive zero of the construction polynomial. If $c\le 1$, then $c-1\le0$, while every summand $(w_j)c^j$ is nonnegative because the weights are natural numbers and $0<c$. Hence $(c-1)\sum_{j=0}^{d-1}w_jc^j\le0$. Also $c^{d-1}>0$, so unfolding \cref{def:construction-root-polynomial-value} gives a strictly negative polynomial value at $c$, contradicting that $c$ is a zero. Therefore $1<c$. -/)
  (title := /-- Largest positive construction root is greater than one -/)
  (latexEnv := "lemma")]
lemma largest_positive_construction_root_gt_one (d : ℕ) (w : ℕ → ℕ) (c : ℝ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hroot : is_largest_positive_construction_root d w c) :
    1 < c := by
  rcases hroot.1 with ⟨hcpos, hcroot⟩
  by_contra hnot
  have hc_le_one : c ≤ 1 := le_of_not_gt hnot
  have hsum_nonneg :
      0 ≤ ∑ j ∈ Finset.range d, (w j : ℝ) * c ^ j := by
    refine Finset.sum_nonneg ?_
    intro j hj
    exact mul_nonneg (Nat.cast_nonneg (w j)) (pow_nonneg hcpos.le j)
  have hmain_nonpos :
      (c - 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * c ^ j) ≤ 0 := by
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc_le_one) hsum_nonneg
  have hpow_pos : 0 < c ^ (d - 1) := pow_pos hcpos _
  have hpoly_neg : construction_root_polynomial_value d w c < 0 := by
    unfold construction_root_polynomial_value
    linarith
  linarith

@[blueprint "thm:erdos1051-construction"
  (statement := /-- Fix $d\ge 1$ and a sequence of non-negative integer weights $w_0,w_1,\ldots$ with $w_{d-1}\ge 1$. Let $c$ be the largest positive root of the construction polynomial
  \[
    (x-1)\sum_{j=0}^{d-1}w_jx^j-x^{d-1}.
  \]
  Then, for every real number $C>1$, there exists a positive strictly increasing sequence of integers $(a_n)_{n\ge0}$ such that $a_n^{1/c^n}\to C$ and
  \[
    \sum_{n\ge0}{1\over a_n^{w_0}a_{n+1}^{w_1}\cdots a_{n+d-1}^{w_{d-1}}}
  \]
  is rational. -/)
  (proof := /-- The hypothesis that $c$ is the largest positive construction root gives $1<c$ by \cref{lem:largest-positive-construction-root-gt-one}. Since \cref{def:is-largest-positive-construction-root} also says that $c$ is a zero of the construction polynomial, all hypotheses of \cref{lem:weighted-rational-construction} are satisfied. Applying that lemma gives a positive strictly increasing sequence $a$ with the required root-scale limit and rational weighted reciprocal sum. -/)
  (title := /-- General rational construction theorem -/)
  (latexEnv := "theorem")]
theorem erdos1051_construction (d : ℕ) (w : ℕ → ℕ) (c C : ℝ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hroot : is_largest_positive_construction_root d w c)
    (hC : 1 < C) :
    ∃ a : ℕ → ℕ, positive_nat_seq a ∧ StrictMono a ∧
      tends_to_finite_at_root a c C ∧
      ∃ q : ℚ, weighted_series_sum d w a (fun _ => 1) = q := by
  have hc : 1 < c := largest_positive_construction_root_gt_one d w c hd hwlast hroot
  have hcroot : construction_root_polynomial_value d w c = 0 := hroot.1.2
  exact weighted_rational_construction d w c C hd hwlast hC hc hcroot

@[blueprint "lem:unit-weights-construction-root-equation"
  (statement := /-- For every positive integer $d$ and real number $\psi$, if $\psi^d=\psi^{d-1}+1$, then $\psi$ satisfies the construction root equation with all weights equal to one. -/)
  (proof := /-- By \cref{def:unit-weights, def:construction-root-polynomial-value}, the construction polynomial with all weights equal to one is $(x-1)(1+x+\cdots+x^{d-1})-x^{d-1}$. The finite geometric-sum identity rewrites $(\psi-1)(1+\psi+\cdots+\psi^{d-1})$ as $\psi^d-1$, so the value of the construction polynomial at $\psi$ is $\psi^d-1-\psi^{d-1}$. Substituting the hypothesis $\psi^d=\psi^{d-1}+1$ gives zero. -/)
  (title := /-- Unit-weight construction root identity -/)
  (latexEnv := "lemma")]
lemma unit_weights_construction_root_equation (d : ℕ) (ψ : ℝ)
    (hd : 0 < d)
    (hψ : ψ ^ d = ψ ^ (d - 1) + 1) :
    construction_root_polynomial_value d unit_weights ψ = 0 := by
  unfold construction_root_polynomial_value unit_weights
  simp only [Nat.cast_one, one_mul]
  rw [mul_geom_sum]
  rw [hψ]
  ring

@[blueprint "thm:erdos1051-sharp-construction"
  (statement := /-- Fix $d\ge1$ and let $\psi>1$ be the unique positive real solution of $\psi^d=\psi^{d-1}+1$. For every $C>1$ there exists a strictly increasing positive-integer sequence $a_n$ such that $a_n^{1/\psi^n}\to C$ and $\sum_{n\ge0}1/(a_n\cdots a_{n+d-1})$ is rational. -/)
  (proof := /-- By \cref{lem:unit-weights-construction-root-equation}, the hypotheses $0<d$ and $\psi^d=\psi^{d-1}+1$ give that $\psi$ is a zero of the construction root polynomial for the unit weights. The definition \cref{def:unit-weights} gives $1\le w_{d-1}$ for these weights, so \cref{lem:weighted-rational-construction}, applied with $w_j=1$ and $c=\psi$, yields a positive strictly increasing sequence $a$ with $a_n^{1/\psi^n}\to C$ and rational weighted reciprocal sum. Finally \cref{lem:unit-weighted-series-eq-length-product-series} identifies that weighted sum with the length-$d$ reciprocal product series, giving the required rational value. -/)
  (title := /-- Sharp rational construction theorem -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_construction (d : ℕ) (ψ C : ℝ)
    (hd : 0 < d)
    (hψ_gt : 1 < ψ)
    (hψ_eq : ψ ^ d = ψ ^ (d - 1) + 1)
    (hψ_unique : ∀ x : ℝ, 0 < x → x ^ d = x ^ (d - 1) + 1 → x = ψ)
    (hC : 1 < C) :
    ∃ a : ℕ → ℕ, positive_nat_seq a ∧ StrictMono a ∧
      tends_to_finite_at_root a ψ C ∧
      ∃ q : ℚ, length_product_series d a = q := by
  have hroot : construction_root_polynomial_value d unit_weights ψ = 0 :=
    unit_weights_construction_root_equation d ψ hd hψ_eq
  have hwlast : 1 ≤ unit_weights (d - 1) := by
    simp [unit_weights]
  rcases weighted_rational_construction d unit_weights ψ C hd hwlast hC hψ_gt hroot with
    ⟨a, ha_pos, ha_mono, ha_lim, q, hq⟩
  refine ⟨a, ha_pos, ha_mono, ha_lim, ?_⟩
  refine ⟨q, ?_⟩
  rw [← unit_weighted_series_eq_length_product_series d a]
  exact hq

@[blueprint "thm:erdos-graham-original"
  (statement := /-- For every sequence $(a_n)_{n\ge 0}$ of positive integers, if $(a_n)$ is strictly increasing and there exists a real number $\theta>1$ such that $\theta\le a_n^{1/2^n}$ for all sufficiently large $n$, then $\sum_{n\ge0}1/(a_n a_{n+1})$ is irrational. -/)
  (proof := /-- By \cref{lem:liminf-base-two-implies-phi-growth}, the base-$2$ lower-bound hypothesis gives $a_n^{1/\varphi^n}\to+\infty$. A strictly increasing sequence is monotone. The golden ratio is greater than $1$, satisfies $\varphi^2=\varphi+1$, and elementary algebra shows that it is the only positive real solution of $x^2=x+1$. Therefore \cref{thm:erdos1051-sharp-irrational}, applied with $d=2$ and $\psi=\varphi$, proves that $\sum_{n\ge0}1/(a_n a_{n+1})$ is irrational. -/)
  (title := /-- The Erdos-Graham question -/)
  (latexEnv := "theorem")]
theorem erdos_graham_original (a : ℕ → ℕ)
    (ha_pos : positive_nat_seq a)
    (hstrict : StrictMono a)
    (hlim : liminf_greater_than_one_at_base a 2) :
    Irrational (length_product_series 2 a) := by
  have hgrowth : tends_to_infinity_at_root a Real.goldenRatio :=
    liminf_base_two_implies_phi_growth a ha_pos hstrict hlim
  have hψ_eq : Real.goldenRatio ^ 2 = Real.goldenRatio ^ (2 - 1) + 1 := by
    simpa using Real.goldenRatio_sq
  have hψ_unique :
      ∀ x : ℝ, 0 < x → x ^ 2 = x ^ (2 - 1) + 1 → x = Real.goldenRatio := by
    intro x hx hx_eq
    norm_num at hx_eq ⊢
    nlinarith [hx_eq, Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  exact erdos1051_sharp_irrational 2 Real.goldenRatio a
    (by norm_num) Real.one_lt_goldenRatio hψ_eq hψ_unique ha_pos
    hstrict.monotone hgrowth

end
