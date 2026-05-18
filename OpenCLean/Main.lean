import Mathlib
import Architect

set_option linter.all false
set_option maxHeartbeats 0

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
  (statement := /-- The denominator-clearing factor $D_N$ is the product of the first $N+1$ terms of $a_n^W$ in shifted indexing. -/)
  (title := /-- Denominator-clearing factors -/)
  (latexEnv := "definition")]
def denominator_clearing_factor (W : ℕ) (a : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∏ k ∈ Finset.range (N + 1), (a k) ^ W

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
        ((denominator_clearing_factor W a N : ℝ) ^ M ≤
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

@[blueprint "lem:dyadic-tail-polynomial-bound"
  (statement := /-- Let $x_k$ be non-decreasing and positive on $[Q,R]$, and let $0\le y_k\le (k+1)^\eta$. If $x_k\ge (k+1)^{1+\tau}$ on $[Q,R]$ with $0\le\eta<\tau$, then $\sum_{k=Q}^R y_k/x_k$ is bounded by a constant multiple of $x_Q^{-(\tau-\eta)/(1+\tau)}$. -/)
  (proof := /-- Partition the indices according to the dyadic size of $x_k$ relative to $x_Q$. In each dyadic block the lower bound on $x_k$ bounds the number of possible indices and the upper bound on $y_k$ bounds the total numerator contribution. Summing the resulting geometric series gives the stated estimate. -/)
  (title := /-- Polynomial dyadic tail estimate -/)
  (latexEnv := "lemma")]
lemma dyadic_tail_polynomial_bound (x y : ℕ → ℝ) (η τ : ℝ) (Q R : ℕ)
    (hQR : Q ≤ R)
    (hx_mono : Monotone x)
    (hx_pos : ∀ k : ℕ, Q ≤ k → k ≤ R → 0 < x k)
    (hy_nonneg : ∀ k : ℕ, Q ≤ k → k ≤ R → 0 ≤ y k)
    (hy_bound : ∀ k : ℕ, Q ≤ k → k ≤ R → y k ≤ ((k : ℝ) + 1) ^ η)
    (hx_poly : ∀ k : ℕ, Q ≤ k → k ≤ R → ((k : ℝ) + 1) ^ (1 + τ) ≤ x k)
    (hη : 0 ≤ η)
    (hητ : η < τ) :
    ∃ C : ℝ, 0 < C ∧
      ∑ k ∈ Finset.Icc Q R, y k / x k ≤ C / ((x Q) ^ polynomial_tail_exponent η τ) := by
  sorry

@[blueprint "lem:dyadic-tail-exponential-bound"
  (statement := /-- Let $x_k$ be non-decreasing and positive on $[Q,R]$, and let $0\le y_k\le (k+1)^\eta$. If $x_k\ge e^k$ on $[Q,R]$, then $\sum_{k=Q}^R y_k/x_k$ is bounded by a constant multiple of $(\log x_Q)^{1+\eta}/x_Q$. -/)
  (proof := /-- Use the same dyadic decomposition as in the polynomial estimate. In a block with $2^j x_Q\le x_k\le 2^{j+1}x_Q$, the exponential lower bound gives $k\ll j+\log x_Q$, and hence the total numerator contribution is $O((j+\log x_Q)^{1+\eta})$. Summation over $j$ gives the claimed logarithmic bound. -/)
  (title := /-- Exponential dyadic tail estimate -/)
  (latexEnv := "lemma")]
lemma dyadic_tail_exponential_bound (x y : ℕ → ℝ) (η : ℝ) (Q R : ℕ)
    (hQR : Q ≤ R)
    (hx_mono : Monotone x)
    (hx_pos : ∀ k : ℕ, Q ≤ k → k ≤ R → 0 < x k)
    (hy_nonneg : ∀ k : ℕ, Q ≤ k → k ≤ R → 0 ≤ y k)
    (hy_bound : ∀ k : ℕ, Q ≤ k → k ≤ R → y k ≤ ((k : ℝ) + 1) ^ η)
    (hx_exp : ∀ k : ℕ, Q ≤ k → k ≤ R → Real.exp (k : ℝ) ≤ x k)
    (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 < C ∧
      ∑ k ∈ Finset.Icc Q R, y k / x k ≤ C * ((Real.log (x Q)) ^ (1 + η)) / x Q := by
  sorry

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
    by_cases hPN : P ≤ N
    · have hlen : Q + 1 - P = (N - P) + (d - 1) := by omega
      rw [hlen, Finset.sum_range_add]
      have hd_succ : d = (d - 1) + 1 := by omega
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
        nlinarith [mul_le_mul_of_nonneg_left hterm_le hcoef_nonneg]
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
          nlinarith [hcoeff_times_le]
        have hscalar_part :
            ((w (d - 1) : ℝ) * c ^ (Q + 1)) *
                (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) -
              (w (d - 1) : ℝ) * (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) ≤
            -1 / (((Q : ℝ) + 1) ^ 2 + 1) *
              (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) := by
          have heps_nonneg : 0 ≤ (1 : ℝ) / ((((Q : ℝ) + 1) ^ 2) + 1) := by positivity
          have hcQM_nonneg : 0 ≤ c ^ (Q + 1) * root_scaled_log a c (Q + 1) := by positivity
          rw [hMdiv_sub, hdelta_loss]
          ring_nf
          have heps_nonneg' : 0 ≤ (2 + (Q : ℝ) * 2 + (Q : ℝ) ^ 2)⁻¹ := by positivity
          have hcQM_nonneg' : 0 ≤ c * c ^ Q * root_scaled_log a c (1 + Q) := by
            exact mul_nonneg (mul_nonneg (le_of_lt hcpos) (pow_nonneg (le_of_lt hcpos) Q))
              (hscaled_log_nonneg (1 + Q))
          have hprod_nonneg :
              0 ≤ c * c ^ Q * root_scaled_log a c (1 + Q) *
                (2 + (Q : ℝ) * 2 + (Q : ℝ) ^ 2)⁻¹ := by
            exact mul_nonneg hcQM_nonneg' heps_nonneg'
          nlinarith [hwlast_real, hprod_nonneg]
        exact le_trans hcoeff_part hscalar_part
      nlinarith [hactual_le, hloss_le]
    · have hNP : N < P := by omega
      have hlen_den : d = (P - N) + ((Q + 1 - P) + 1) := by omega
      rw [hlen_den, Finset.sum_range_add]
      rw [Finset.sum_range_succ]
      have hshift₂ : ∀ x : ℕ, N + (P - N + x) = P + x := by
        intro x
        omega
      have hlast₂ : N + (P - N + (Q + 1 - P)) = Q + 1 := by omega
      have hlast_w₂ : P - N + (Q + 1 - P) = d - 1 := by omega
      have hlast_idx₂ : P + (Q + 1 - P) = Q + 1 := by omega
      simp [hshift₂, hlast_w₂]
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
        nlinarith [mul_le_mul_of_nonneg_left hterm_le hcoef_nonneg]
      have hd_succ₂ : d = (d - 1) + 1 := by omega
      have hlast_full₂ : N + (d - 1) = Q + 1 := by omega
      have hcminus_pos₂ : 0 < c - 1 := by linarith
      have hroot_split₂ :
          (c - 1) *
              ((∑ x ∈ Finset.range (d - 1), (w x : ℝ) * c ^ x) +
                (w (d - 1) : ℝ) * c ^ (d - 1)) =
            (W : ℝ) * c ^ (d - 1) := by
        have hsum :
            (∑ x ∈ Finset.range d, (w x : ℝ) * c ^ x) =
              (∑ x ∈ Finset.range (d - 1), (w x : ℝ) * c ^ x) +
                (w (d - 1) : ℝ) * c ^ (d - 1) := by
          rw [hd_succ₂, Finset.sum_range_succ]
          have hpred : d - 1 + 1 = d := Nat.succ_pred_eq_of_pos hd
          simp [hpred]
        unfold weighted_root_polynomial_value at hroot
        rw [hsum] at hroot
        exact sub_eq_zero.mp hroot
      have hcoeff_identity₂ :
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
        field_simp [ne_of_gt hcminus_pos₂]
        ring_nf
        rw [hsum_expand]
        nlinarith [hroot_split₂, hgeom]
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
        nlinarith [hcoeff_scaled_eq, hnonneg_prefix_coeff]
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
        nlinarith [hfull_split₂, hprefix_coeff_nonneg₂, hfull_coeff_le₂]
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
        nlinarith [hbefore_nonneg, hoverlap_le, htail_factor₂]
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
          nlinarith [hcoeff_times_le₂]
        have hscalar_part₂ :
            ((w (d - 1) : ℝ) * c ^ (Q + 1)) *
                (root_scaled_log a c (Q + 1) / (1 + delta_sequence Q)) -
              (w (d - 1) : ℝ) * (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) ≤
            -1 / (((Q : ℝ) + 1) ^ 2 + 1) *
              (c ^ (Q + 1) * root_scaled_log a c (Q + 1)) := by
          rw [hMdiv_sub₂, hdelta_loss₂]
          ring_nf
          have heps_nonneg' : 0 ≤ (2 + (Q : ℝ) * 2 + (Q : ℝ) ^ 2)⁻¹ := by positivity
          have hcQM_nonneg' : 0 ≤ c * c ^ Q * root_scaled_log a c (1 + Q) := by
            exact mul_nonneg (mul_nonneg (le_of_lt hcpos) (pow_nonneg (le_of_lt hcpos) Q))
              (hscaled_log_nonneg (1 + Q))
          have hprod_nonneg :
              0 ≤ c * c ^ Q * root_scaled_log a c (1 + Q) *
                (2 + (Q : ℝ) * 2 + (Q : ℝ) ^ 2)⁻¹ := by
            exact mul_nonneg hcQM_nonneg' heps_nonneg'
          nlinarith [hwlast_real₂, hprod_nonneg]
        exact le_trans hcoeff_part₂ hscalar_part₂
      simp [hlast_full₂]
      nlinarith [hactual_le₂, hloss_le₂]

@[blueprint "lem:weighted-tail-case-large-denominator"
  (statement := /-- In the large-denominator case, the Mahler-scaled weighted tails have limit inferior zero. -/)
  (proof := /-- Apply \cref{lem:dyadic-tail-polynomial-bound} to the weighted denominators from the first large index onward. The large-denominator assumption makes the next denominator dominate a sufficiently high power of the clearing factor, and the choice of exponent forces the scaled tail to tend to zero along those indices. -/)
  (title := /-- Tail estimate in the large-denominator case -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_large_denominator (d : ℕ) (w : ℕ → ℕ) (W : ℕ)
    (c : ℝ) (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ)
    (hcase : large_denominator_case d w W a η τ) :
    has_zero_liminf_at_top
      (fun N : ℕ => (denominator_clearing_factor W a N : ℝ) * weighted_tail d w a b N) := by
  sorry_using [dyadic_tail_polynomial_bound]

@[blueprint "lem:weighted-tail-case-exponential-sequence"
  (statement := /-- If all terms satisfy $a_n\ge e^n$, then the Mahler-scaled weighted tails have limit inferior zero along the peak indices. -/)
  (proof := /-- The peak indices supplied by \cref{lem:borel-peak-indices-infinite} give the strict local loss in \cref{lem:weighted-local-peak-bound}. Since every denominator is exponentially large, \cref{lem:dyadic-tail-exponential-bound} bounds the analytic tail by a logarithmic factor divided by the next denominator. The exponential loss from the local peak dominates this logarithmic factor, so the scaled tails tend to zero along the peak subsequence. -/)
  (title := /-- Tail estimate in the exponential case -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_exponential_sequence (d : ℕ) (w : ℕ → ℕ) (W : ℕ)
    (c : ℝ) (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ)
    (hcase : exponential_sequence_case a) :
    has_zero_liminf_at_top
      (fun N : ℕ => (denominator_clearing_factor W a N : ℝ) * weighted_tail d w a b N) := by
  sorry_using [borel_peak_indices_infinite, weighted_local_peak_bound, dyadic_tail_exponential_bound]

@[blueprint "lem:weighted-tail-case-mixed"
  (statement := /-- If the large-denominator case fails and the exponential lower bound fails infinitely often, then the Mahler-scaled weighted tails still have limit inferior zero. -/)
  (proof := /-- Choose a large peak index after the last recent failure of the exponential lower bound. The initial part of the tail is controlled by \cref{lem:weighted-local-peak-bound} together with \cref{lem:dyadic-tail-exponential-bound}; the remaining tail is controlled by \cref{lem:dyadic-tail-polynomial-bound}. The failure of the large-denominator case bounds the clearing factors across the intervening gap, and the peak height tends to infinity, so both pieces tend to zero. The peaks are again supplied by \cref{lem:borel-peak-indices-infinite}. -/)
  (title := /-- Tail estimate in the mixed case -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed (d : ℕ) (w : ℕ → ℕ) (W : ℕ)
    (c : ℝ) (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ)
    (hcase : mixed_sequence_case d w W a η τ) :
    has_zero_liminf_at_top
      (fun N : ℕ => (denominator_clearing_factor W a N : ℝ) * weighted_tail d w a b N) := by
  sorry_using [weighted_local_peak_bound, dyadic_tail_exponential_bound, dyadic_tail_polynomial_bound,
    borel_peak_indices_infinite]

@[blueprint "lem:weighted-tail-liminf-zero"
  (statement := /-- Under the weighted irrationality hypotheses, the Mahler-scaled tails $D_Nr_N$ have limit inferior zero. -/)
  (proof := /-- Split into the three alternatives treated in \cref{lem:weighted-tail-case-large-denominator}, \cref{lem:weighted-tail-case-exponential-sequence}, and \cref{lem:weighted-tail-case-mixed}. These alternatives correspond respectively to infinitely many very large next denominators, an eventual exponential lower bound for all terms, and the remaining mixed situation after discarding a finite prefix. -/)
  (title := /-- Zero liminf for weighted tails -/)
  (latexEnv := "lemma")]
lemma weighted_tail_liminf_zero (d : ℕ) (w : ℕ → ℕ) (W : ℕ) (c : ℝ)
    (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ) :
    has_zero_liminf_at_top
      (fun N : ℕ => (denominator_clearing_factor W a N : ℝ) * weighted_tail d w a b N) := by
  sorry_using [weighted_tail_case_large_denominator, weighted_tail_case_exponential_sequence,
    weighted_tail_case_mixed]

@[blueprint "lem:weighted-series-mahler-reduction"
  (statement := /-- If the weighted hypotheses hold and the corresponding Mahler-scaled tails have limit inferior zero, then the weighted series is irrational. -/)
  (proof := /-- The denominator-clearing factors clear every weighted denominator in the corresponding partial sum. The terms are non-negative and positive infinitely often by the positivity hypotheses. Applying \cref{lem:mahler-criterion-for-real-series} to the weighted summands and using the assumed zero limit inferior of the scaled tails gives irrationality of the weighted series. -/)
  (title := /-- Mahler reduction for weighted series -/)
  (latexEnv := "lemma")]
lemma weighted_series_mahler_reduction (d : ℕ) (w : ℕ → ℕ) (W : ℕ) (c : ℝ)
    (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ)
    (htail : has_zero_liminf_at_top
      (fun N : ℕ => (denominator_clearing_factor W a N : ℝ) * weighted_tail d w a b N)) :
    Irrational (weighted_series_sum d w a b) := by
  sorry_using [mahler_criterion_for_real_series]

@[blueprint "thm:erdos1051-general"
  (statement := /-- Fix $d\ge 1$, weights $w_0,\ldots,w_{d-1}$ with $w_{d-1}\ge1$, their maximum $W$, and the unique positive real number $c>1$ satisfying $(c-1)\sum_{j=0}^{d-1}w_jc^j-Wc^{d-1}=0$. Let $a_n,b_n$ be positive integer sequences, with $a_n$ non-decreasing. If $0<\eta<\tau$, $b_n\le(n+1)^\eta$, $\prod_{j=0}^{d-1}a_{n+j}^{w_j}\ge(n+1)^{1+\tau}$ for every $n$, and $a_n^{1/c^n}$ is arbitrarily large along arbitrarily large indices, then the weighted reciprocal-product series is irrational. -/)
  (proof := /-- By \cref{lem:weighted-tail-liminf-zero}, the scaled tails attached to the clearing factors have limit inferior zero. The Mahler reduction in \cref{lem:weighted-series-mahler-reduction} then applies to the weighted series and proves irrationality. -/)
  (title := /-- Weighted irrationality theorem -/)
  (latexEnv := "theorem")]
theorem erdos1051_general (d : ℕ) (w : ℕ → ℕ) (W : ℕ) (c : ℝ)
    (a b : ℕ → ℕ) (η τ : ℝ)
    (h : weighted_irrationality_hypotheses d w W c a b η τ) :
    Irrational (weighted_series_sum d w a b) := by
  sorry_using [weighted_tail_liminf_zero, weighted_series_mahler_reduction]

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

@[blueprint "lem:sharp-irrationality-reduction"
  (statement := /-- The sharp all-ones irrationality statement follows from the weighted theorem after the all-ones specialization and a finite-prefix normalization of the eventual polynomial lower bound. -/)
  (proof := /-- The all-ones maximum and root equation are supplied by \cref{lem:unit-weights-maximum} and \cref{lem:unit-weights-general-root-equation}. The growth hypothesis gives an eventual polynomial lower bound by \cref{lem:eventual-polynomial-lower-bound-from-sharp-growth}. After discarding a finite prefix and transferring irrationality back by \cref{lem:finite-prefix-reduction-for-irrationality}, the hypotheses of \cref{thm:erdos1051-general} are met. Finally \cref{lem:unit-weighted-series-eq-length-product-series} identifies the weighted series with the desired length-product series. -/)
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
  sorry_using [unit_weights_maximum, unit_weights_general_root_equation,
    eventual_polynomial_lower_bound_from_sharp_growth, finite_prefix_reduction_for_irrationality,
    erdos1051_general, unit_weighted_series_eq_length_product_series]

@[blueprint "thm:erdos1051-sharp-irrational"
  (statement := /-- Fix $d\ge1$ and let $\psi>1$ be the unique positive real solution of $\psi^d=\psi^{d-1}+1$. If $a_n$ is a non-decreasing positive-integer sequence and $a_n^{1/\psi^n}\to+\infty$, then $\sum_{n\ge0}1/(a_n\cdots a_{n+d-1})$ is irrational. -/)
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
  sorry_using [sharp_irrationality_reduction]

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

@[blueprint "lem:admissible-sums-finite-union-intervals"
  (statement := /-- Under the construction bounds, the set of weighted sums obtained from all admissible choices $\beta_n\le a_n\le\gamma_n$ is a non-empty finite union of non-degenerate closed bounded intervals. -/)
  (proof := /-- For large $N$, fixing the first $N$ terms gives a closed interval of possible continuations. The endpoint comparison in the source proof shows that the intervals obtained by varying $a_{N+1}$ overlap and cover the parent interval. Iterating from a sufficiently large initial level expresses the full value set as a finite union of non-degenerate closed intervals. -/)
  (title := /-- Interval filling for admissible sums -/)
  (latexEnv := "lemma")]
lemma admissible_sums_finite_union_intervals (d : ℕ) (w β γ : ℕ → ℕ)
    (h : construction_bounds d w β γ) :
    ∃ F : Finset (ℝ × ℝ), F.Nonempty ∧
      (∀ I : ℝ × ℝ, I ∈ F → I.1 < I.2) ∧
      rational_value_set d w β γ = ⋃ I ∈ F, Set.Icc I.1 I.2 := by
  sorry

@[blueprint "lem:admissible-sums-contain-rational"
  (statement := /-- Under the construction bounds, some admissible sequence has rational weighted sum. -/)
  (proof := /-- By \cref{lem:admissible-sums-finite-union-intervals}, the admissible value set is a non-empty finite union of non-degenerate closed intervals. Choosing one interval and using density of the rationals in the real line gives a rational value in the admissible value set, which is realized by an admissible sequence by definition of that set. -/)
  (title := /-- Rational value in the admissible set -/)
  (latexEnv := "lemma")]
lemma admissible_sums_contain_rational (d : ℕ) (w β γ : ℕ → ℕ)
    (h : construction_bounds d w β γ) :
    ∃ a : ℕ → ℕ, admissible_box β γ a ∧
      ∃ q : ℚ, weighted_series_sum d w a (fun _ => 1) = q := by
  sorry_using [admissible_sums_finite_union_intervals]

@[blueprint "lem:floor-construction-bounds"
  (statement := /-- Let $C>1$ and let $c>1$ satisfy the construction root equation. The floor-defined sequences $\beta_n=\lfloor C^{c^{n+1}+(n+1)^2+1}\rfloor$ and $\gamma_n=\lfloor C^{c^{n+1}+(n+1)^2+(n+1)}\rfloor$ satisfy the construction bounds. -/)
  (proof := /-- The exponents defining $\beta_n$ and $\gamma_n$ are increasing, and the upper exponent exceeds the lower exponent. The ratio $\beta_n/\gamma_n$ tends to zero because the exponent gap is $n$. The defining root equation cancels the exponential terms in the construction limit condition, leaving a dominant $n^2+O(n)$ exponent. The convergence of the lower-endpoint reciprocal series follows from the rapid double-exponential growth. -/)
  (title := /-- Floor endpoints satisfy the construction hypotheses -/)
  (latexEnv := "lemma")]
lemma floor_construction_bounds (d : ℕ) (w : ℕ → ℕ) (c C : ℝ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hC : 1 < C)
    (hc : 1 < c)
    (hroot : construction_root_polynomial_value d w c = 0) :
    construction_bounds d w (lower_construction_bound C c) (upper_construction_bound C c) := by
  sorry

@[blueprint "lem:admissible-floor-sequence-growth"
  (statement := /-- Every sequence lying between the floor-defined bounds has root-scale limit $C$ at the construction scale $c$. -/)
  (proof := /-- The logarithms of the lower and upper floor bounds are both $c^{n+1}\log C+o(c^{n+1})$. Any admissible sequence is squeezed between them, and therefore $a_n^{1/c^n}$ tends to $C$ after accounting for the fixed index shift. -/)
  (title := /-- Growth of admissible floor sequences -/)
  (latexEnv := "lemma")]
lemma admissible_floor_sequence_growth (c C : ℝ) (a : ℕ → ℕ)
    (hC : 1 < C)
    (hc : 1 < c)
    (ha : admissible_box (lower_construction_bound C c) (upper_construction_bound C c) a) :
    tends_to_finite_at_root a c C := by
  sorry

@[blueprint "lem:finite-prefix-strictification-preserves-sum-and-growth"
  (statement := /-- If an eventually strictly increasing sequence has the desired finite root-scale limit and rational weighted sum, then changing only finitely many initial terms can make it strictly increasing everywhere while preserving both properties. -/)
  (proof := /-- The eventual strict increase leaves a finite initial block to adjust. The double-exponential tail growth leaves room to replace that block by a strictly increasing positive block below the unchanged tail. A finite change does not affect the root-scale limit, and it changes the weighted sum by a rational finite correction, so rationality is preserved. -/)
  (title := /-- Strictification by finite-prefix modification -/)
  (latexEnv := "lemma")]
lemma finite_prefix_strictification_preserves_sum_and_growth (d : ℕ) (w : ℕ → ℕ)
    (c C : ℝ) (a : ℕ → ℕ)
    (hd : 0 < d)
    (hwlast : 1 ≤ w (d - 1))
    (hgrowth : tends_to_finite_at_root a c C)
    (hrat : ∃ q : ℚ, weighted_series_sum d w a (fun _ => 1) = q)
    (heventual_strict : Filter.Eventually (fun n : ℕ => a n < a (n + 1)) atTop) :
    ∃ a' : ℕ → ℕ, positive_nat_seq a' ∧ StrictMono a' ∧
      tends_to_finite_at_root a' c C ∧
      ∃ q : ℚ, weighted_series_sum d w a' (fun _ => 1) = q := by
  sorry

@[blueprint "lem:weighted-rational-construction"
  (statement := /-- If $C>1$ and $c>1$ satisfies the construction root equation for the weights, then there is a strictly increasing positive-integer sequence with root-scale limit $C$ whose weighted all-numerator-one series is rational. -/)
  (proof := /-- The floor endpoints satisfy the construction hypotheses by \cref{lem:floor-construction-bounds}. Hence \cref{lem:admissible-sums-contain-rational} gives an admissible sequence with rational weighted sum. Its root-scale limit is $C$ by \cref{lem:admissible-floor-sequence-growth}. The sequence is eventually strictly increasing from the growth of the endpoints, and \cref{lem:finite-prefix-strictification-preserves-sum-and-growth} modifies only finitely many initial terms to obtain a strictly increasing positive sequence without changing the limit or rationality property. -/)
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
  sorry_using [floor_construction_bounds, admissible_sums_contain_rational,
    admissible_floor_sequence_growth, finite_prefix_strictification_preserves_sum_and_growth]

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
  (proof := /-- The all-ones construction root identity is \cref{lem:unit-weights-construction-root-equation}. Applying the weighted rational construction \cref{lem:weighted-rational-construction} with all weights equal to one gives a strictly increasing positive sequence with rational weighted sum and root-scale limit $C$. The identification \cref{lem:unit-weighted-series-eq-length-product-series} converts the weighted sum into the stated length-product sum. -/)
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
  sorry_using [unit_weights_construction_root_equation, weighted_rational_construction,
    unit_weighted_series_eq_length_product_series]

@[blueprint "thm:erdos-graham-original"
  (statement := /-- If $a_n$ is a strictly increasing positive-integer sequence and $\liminf_{n\to\infty} a_n^{1/2^n}>1$, then $\sum_{n\ge0}1/(a_n a_{n+1})$ is irrational. -/)
  (proof := /-- By \cref{lem:liminf-base-two-implies-phi-growth}, the base-$2$ lower-limit hypothesis implies the golden-ratio root-scale growth required by the sharp irrationality theorem. Since the golden ratio satisfies $\varphi^2=\varphi+1$, \cref{thm:erdos1051-sharp-irrational} with $d=2$ gives the irrationality of the two-term reciprocal product series. -/)
  (title := /-- The Erdos-Graham question -/)
  (latexEnv := "theorem")]
theorem erdos_graham_original (a : ℕ → ℕ)
    (ha_pos : positive_nat_seq a)
    (hstrict : StrictMono a)
    (hlim : liminf_greater_than_one_at_base a 2) :
    Irrational (length_product_series 2 a) := by
  sorry_using [liminf_base_two_implies_phi_growth, erdos1051_sharp_irrational]

end
