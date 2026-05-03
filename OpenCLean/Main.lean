import Mathlib
import Architect

open scoped BigOperators Topology

set_option linter.all false
set_option maxHeartbeats 0

@[blueprint "def:positive-nat-seq"
  (statement := /-- A sequence $a : \mathbb N \to \mathbb N$ is a sequence of positive
    integers if every term is strictly positive. In this blueprint, Lean index $n$ corresponds
    to the paper's first-indexed term $a_{n+1}$. -/)
  (title := /-- Positive integer sequences -/)
  (latexEnv := "definition")]
def positive_nat_seq (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < a n

@[blueprint "def:normalized-by"
  (statement := /-- For a real base $c$ and a positive integer sequence $a$, define
    $A_c(n)=a_n^{1/c^n}$. This is the normalized growth quantity used in all
    liminf, limsup, and limit hypotheses. -/)
  (title := /-- Normalized growth term -/)
  (latexEnv := "definition")]
noncomputable def normalized_by (base : ℝ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (a n : ℝ) ^ ((base ^ n)⁻¹ : ℝ)

@[blueprint "def:normalized-unbounded"
  (statement := /-- The normalized growth $a_n^{1/c^n}$ has infinite limsup if it is
    unbounded above on $\mathbb N$. -/)
  (title := /-- Infinite normalized limsup -/)
  (latexEnv := "definition")]
def normalized_unbounded (base : ℝ) (a : ℕ → ℕ) : Prop :=
  ∀ A : ℝ, ∃ n : ℕ, A < normalized_by base a n

@[blueprint "def:unweighted-window"
  (statement := /-- The unweighted length-$d$ denominator window beginning at $n$ is
    $a_n a_{n+1}\cdots a_{n+d-1}$. -/)
  (title := /-- Unweighted denominator window -/)
  (latexEnv := "definition")]
noncomputable def unweighted_window (d : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∏ j : Fin d, (a (n + j.val) : ℝ)

@[blueprint "def:unweighted-series"
  (statement := /-- The unweighted series attached to $a$ and $d$ is
    $\sum_{n\ge 0} (a_n\cdots a_{n+d-1})^{-1}$, the zero-indexed form of the
    paper's sum from $n=1$. -/)
  (title := /-- Unweighted reciprocal series -/)
  (latexEnv := "definition")]
noncomputable def unweighted_series (d : ℕ) (a : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (unweighted_window d a n)⁻¹

@[blueprint "def:weighted-window"
  (statement := /-- For weights $w_0,\ldots,w_{d-1}$, the weighted denominator window is
    $a_n^{w_0}a_{n+1}^{w_1}\cdots a_{n+d-1}^{w_{d-1}}$. -/)
  (title := /-- Weighted denominator window -/)
  (latexEnv := "definition")]
noncomputable def weighted_window (d : ℕ) (w : Fin d → ℕ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∏ j : Fin d, (a (n + j.val) : ℝ) ^ (w j)

@[blueprint "def:weighted-window-rat"
  (statement := /-- The rational-valued version of the weighted denominator window is used
    for denominator divisibility and finite partial sums. -/)
  (title := /-- Rational weighted denominator window -/)
  (latexEnv := "definition")]
def weighted_window_rat (d : ℕ) (w : Fin d → ℕ) (a : ℕ → ℕ) (n : ℕ) : ℚ :=
  ∏ j : Fin d, (a (n + j.val) : ℚ) ^ (w j)

@[blueprint "def:weighted-series"
  (statement := /-- The weighted series is
    $\sum_{n\ge0} b_n/(a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}})$. -/)
  (title := /-- Weighted reciprocal series -/)
  (latexEnv := "definition")]
noncomputable def weighted_series (d : ℕ) (w : Fin d → ℕ) (a b : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (b n : ℝ) / weighted_window d w a n

@[blueprint "def:rational-real"
  (statement := /-- A real number is rational if it lies in the range of the canonical
    embedding $\mathbb Q\hookrightarrow\mathbb R$. -/)
  (title := /-- Rational real numbers -/)
  (latexEnv := "definition")]
def rational_real (x : ℝ) : Prop :=
  x ∈ Set.range ((↑) : ℚ → ℝ)

@[blueprint "def:is-sharp-base"
  (statement := /-- A real number $\psi$ is the sharp base for $d$ if $\psi>1$, it satisfies
    $\psi^d=\psi^{d-1}+1$, and it is the unique solution with this property above $1$. -/)
  (title := /-- Sharp base equation -/)
  (latexEnv := "definition")]
def is_sharp_base (d : ℕ) (psi : ℝ) : Prop :=
  1 < psi ∧ psi ^ d = psi ^ (d - 1) + 1 ∧
    ∀ theta : ℝ, 1 < theta → theta ^ d = theta ^ (d - 1) + 1 → theta = psi

@[blueprint "def:is-weight-maximum"
  (statement := /-- The number $W$ is the maximum of the finite weight vector $w$ if every
    weight is at most $W$ and some weight is equal to $W$. -/)
  (title := /-- Maximum weight predicate -/)
  (latexEnv := "definition")]
def is_weight_maximum (d : ℕ) (w : Fin d → ℕ) (W : ℕ) : Prop :=
  (∀ j : Fin d, w j ≤ W) ∧ ∃ j : Fin d, w j = W

@[blueprint "def:last-weight-positive"
  (statement := /-- The last weight $w_{d-1}$ is positive. This formulation avoids choosing
    the last element of `Fin d`; when $d>0$, it says every index whose value is $d-1$ has
    weight at least $1$. -/)
  (title := /-- Positive last weight -/)
  (latexEnv := "definition")]
def last_weight_positive (d : ℕ) (w : Fin d → ℕ) : Prop :=
  ∀ j : Fin d, j.val + 1 = d → 1 ≤ w j

@[blueprint "def:weight-polynomial"
  (statement := /-- For weights $w$ and maximum weight $W$, define
    $P_w(X)=(X-1)\sum_{j=0}^{d-1}w_jX^j-WX^{d-1}$. -/)
  (title := /-- Weighted characteristic polynomial -/)
  (latexEnv := "definition")]
noncomputable def weight_polynomial (d : ℕ) (w : Fin d → ℕ) (W : ℕ) : Polynomial ℝ :=
  ((Polynomial.X : Polynomial ℝ) - Polynomial.C (1 : ℝ)) *
      (∑ j : Fin d, Polynomial.C (w j : ℝ) * (Polynomial.X : Polynomial ℝ) ^ j.val) -
    Polynomial.C (W : ℝ) * (Polynomial.X : Polynomial ℝ) ^ (d - 1)

@[blueprint "def:unique-positive-root"
  (statement := /-- A real number $c$ is the unique positive root of a polynomial $P$ if
    $c>0$, $P(c)=0$, and every positive root of $P$ is equal to $c$. -/)
  (title := /-- Unique positive root predicate -/)
  (latexEnv := "definition")]
def unique_positive_root (p : Polynomial ℝ) (c : ℝ) : Prop :=
  0 < c ∧ Polynomial.IsRoot p c ∧
    ∀ x : ℝ, 0 < x → Polynomial.IsRoot p x → x = c

@[blueprint "def:denominator-product"
  (statement := /-- The integer denominator multiplier $D_N$ is
    $\prod_{k=0}^{N}a_k^W$. -/)
  (title := /-- Denominator multiplier -/)
  (latexEnv := "definition")]
def denominator_product (W : ℕ) (a : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∏ k ∈ Finset.range (N + 1), (a k) ^ W

@[blueprint "def:weighted-tail"
  (statement := /-- The tail after $N$ of the weighted series is
    $\sum_{m\ge0} b_{N+1+m}/(a_{N+1+m}^{w_0}\cdots a_{N+d+m}^{w_{d-1}})$. -/)
  (title := /-- Weighted series tail -/)
  (latexEnv := "definition")]
noncomputable def weighted_tail (d : ℕ) (w : Fin d → ℕ) (a b : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑' m : ℕ, (b (N + 1 + m) : ℝ) / weighted_window d w a (N + 1 + m)

@[blueprint "def:negative-condition-term"
  (statement := /-- The interval construction uses the term
    $\prod_{j<d-1}(\beta_{n+j}/\gamma_{n+j+1})^{w_j}\cdot
    (\beta_{n+d-1}/\beta_{n+d})^{w_{d-1}}\beta_{n+d-1}$. The displayed Lean definition
    implements this formula with a conditional for the last index. -/)
  (title := /-- Negative construction growth term -/)
  (latexEnv := "definition")]
noncomputable def negative_condition_term
    (d : ℕ) (w : Fin d → ℕ) (beta gamma : ℕ → ℕ) (n : ℕ) : ℝ :=
  (∏ j : Fin d,
      (if j.val + 1 = d then
        (beta (n + j.val) : ℝ) / (beta (n + j.val + 1) : ℝ)
      else
        (beta (n + j.val) : ℝ) / (gamma (n + j.val + 1) : ℝ)) ^ (w j)) *
    (beta (n + d - 1) : ℝ)

@[blueprint "def:interval-admissible"
  (statement := /-- Two sequences $\beta$ and $\gamma$ form admissible integer intervals if
    both are positive, both are non-decreasing, and $\beta_n\le \gamma_n$ for every $n$. -/)
  (title := /-- Admissible interval data -/)
  (latexEnv := "definition")]
def interval_admissible (beta gamma : ℕ → ℕ) : Prop :=
  positive_nat_seq beta ∧ positive_nat_seq gamma ∧ Monotone beta ∧ Monotone gamma ∧
    ∀ n : ℕ, beta n ≤ gamma n

@[blueprint "lem:mahler-criterion"
  (statement := /-- Let $z_n$ be non-negative rational numbers with infinitely many positive
    terms, and suppose their real series has sum $S$. Let $D_N$ be positive integers such
    that $D_N\sum_{n\le N}z_n$ is an integer for every $N$. If $S$ is rational, then the
    normalized tails $D_N(S-\sum_{n\le N}z_n)$ have strictly positive liminf. -/)
  (proof := /-- Write $S=p/q$ in lowest terms. For each $N$, the number
    $D_N(S-\sum_{n\le N}z_n)$ is a positive rational number whose denominator divides $q$;
    hence it is at least $1/q$. Taking the liminf gives the asserted positive lower bound. -/)
  (title := /-- Mahler's irrationality criterion -/)
  (latexEnv := "lemma")]
lemma mahler_criterion
    (z : ℕ → ℚ) (D : ℕ → ℕ) (S : ℝ)
    (hz_nonneg : ∀ n : ℕ, 0 ≤ z n)
    (hz_pos_inf : Set.Infinite {n : ℕ | 0 < z n})
    (hsum : HasSum (fun n : ℕ => (z n : ℝ)) S)
    (hD_pos : ∀ N : ℕ, 0 < D N)
    (hpartial_int :
      ∀ N : ℕ,
        ∃ m : ℤ,
          (D N : ℚ) * (∑ n ∈ Finset.range (N + 1), z n) = (m : ℚ))
    (hS_rat : rational_real S) :
    0 < Filter.liminf
      (fun N : ℕ =>
        (D N : ℝ) * (S - ∑ n ∈ Finset.range (N + 1), (z n : ℝ)))
      Filter.atTop := by
  sorry

@[blueprint "lem:borel-peak-set-infinite"
  (statement := /-- Let $\delta_n$ and $\mu_n$ be positive real sequences. If
    $\sum_n\delta_n$ converges and $\mu_n$ is unbounded above, then there are infinitely many
    indices $m$ such that $\mu_{m+1}>(1+\delta_m)\mu_k$ for every $k\le m$. -/)
  (proof := /-- If only finitely many such indices existed, choose $N$ after the last one and
    let $M_n=\max_{k\le n}\mu_k$. For every $m\ge N$, failure of the peak condition gives
    $\mu_{m+1}\le (1+\delta_m)M_m$, hence $M_{m+1}\le (1+\delta_m)M_m$. Iteration yields
    $M_n\le M_N\prod_{i<n}(1+\delta_i)$. Since $1+x\le e^x$ and the non-negative partial
    sums of $\delta_i$ are bounded by $\sum_i\delta_i$, the factors
    $\prod_{i<n}(1+\delta_i)$ are bounded by $\exp(\sum_i\delta_i)$. Thus $\mu$ is bounded
    above, contradicting the assumed unboundedness of $\mu$. -/)
  (title := /-- Infinitely many multiplicative peaks -/)
  (latexEnv := "lemma")]
lemma borel_peak_set_infinite
    (delta mu : ℕ → ℝ)
    (hdelta_pos : ∀ n : ℕ, 0 < delta n)
    (hmu_pos : ∀ n : ℕ, 0 < mu n)
    (hdelta_sum : Summable delta)
    (hmu_unbounded : ∀ A : ℝ, ∃ n : ℕ, A < mu n) :
    Set.Infinite {m : ℕ | ∀ k : ℕ, k ≤ m → (1 + delta m) * mu k < mu (m + 1)} := by
  classical
  let P : Set ℕ := {m : ℕ | ∀ k : ℕ, k ≤ m → (1 + delta m) * mu k < mu (m + 1)}
  by_contra hP_infinite
  have hP_finite : Set.Finite P := by
    simpa [P] using (Set.not_infinite.mp hP_infinite)
  rcases hP_finite.exists_le with ⟨B, hB⟩
  let N : ℕ := B + 1
  have hnot_peak : ∀ m : ℕ, N ≤ m → m ∉ P := by
    intro m hmN hmP
    have hm_le_B : m ≤ B := hB m hmP
    dsimp [N] at hmN
    omega
  let M : ℕ → ℝ := fun n : ℕ =>
    (Finset.range (n + 1)).sup' ⟨0, by simp⟩ mu
  have hmu_le_M : ∀ {k n : ℕ}, k ≤ n → mu k ≤ M n := by
    intro k n hkn
    dsimp [M]
    exact Finset.le_sup' (s := Finset.range (n + 1)) (f := mu)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
  have hM_pos : ∀ n : ℕ, 0 < M n := by
    intro n
    exact lt_of_lt_of_le (hmu_pos 0) (hmu_le_M (k := 0) (n := n) (Nat.zero_le n))
  have hM_step : ∀ m : ℕ, N ≤ m → M (m + 1) ≤ (1 + delta m) * M m := by
    intro m hmN
    have hm_not : m ∉ P := hnot_peak m hmN
    have hnot_all : ¬ ∀ k : ℕ, k ≤ m → (1 + delta m) * mu k < mu (m + 1) := by
      simpa [P] using hm_not
    push_neg at hnot_all
    rcases hnot_all with ⟨k, hk_le_m, hmu_succ_le⟩
    have hfactor_nonneg : 0 ≤ 1 + delta m := by
      linarith [hdelta_pos m]
    have hfactor_ge_one : 1 ≤ 1 + delta m := by
      linarith [hdelta_pos m]
    have hsucc_le : mu (m + 1) ≤ (1 + delta m) * M m := by
      exact le_trans hmu_succ_le
        (mul_le_mul_of_nonneg_left (hmu_le_M hk_le_m) hfactor_nonneg)
    have hprev_le : ∀ k : ℕ, k ≤ m → mu k ≤ (1 + delta m) * M m := by
      intro k hk
      have hM_le : M m ≤ (1 + delta m) * M m := by
        have hmul := mul_le_mul_of_nonneg_left hfactor_ge_one (le_of_lt (hM_pos m))
        simpa [mul_comm] using hmul
      exact le_trans (hmu_le_M hk) hM_le
    dsimp [M]
    rw [Finset.sup'_le_iff]
    intro k hk
    have hk_lt : k < m + 1 + 1 := Finset.mem_range.mp hk
    by_cases hk_le_m' : k ≤ m
    · exact hprev_le k hk_le_m'
    · have hk_eq : k = m + 1 := by
        omega
      simpa [hk_eq] using hsucc_le
  have hprod_range_ge_one : ∀ n : ℕ, 1 ≤ ∏ i ∈ Finset.range n, (1 + delta i) := by
    intro n
    exact Finset.one_le_prod (Finset.range n) (by
      intro i
      linarith [hdelta_pos i])
  have hsum_bound :
      ∀ n : ℕ, (∑ i ∈ Finset.range n, delta i) ≤ ∑' i : ℕ, delta i := by
    intro n
    exact hdelta_sum.sum_le_tsum (Finset.range n) (by
      intro i hi
      exact le_of_lt (hdelta_pos i))
  have hprod_exp_bound :
      ∀ n : ℕ,
        (∏ i ∈ Finset.range n, (1 + delta i)) ≤
          Real.exp (∑ i ∈ Finset.range n, delta i) := by
    intro n
    calc
      (∏ i ∈ Finset.range n, (1 + delta i)) ≤
          ∏ i ∈ Finset.range n, Real.exp (delta i) := by
        exact Finset.prod_le_prod (by
          intro i hi
          linarith [hdelta_pos i]) (by
          intro i hi
          simpa [add_comm] using Real.add_one_le_exp (delta i))
      _ = Real.exp (∑ i ∈ Finset.range n, delta i) := by
        exact (Real.exp_sum (Finset.range n) delta).symm
  have hprod_bound :
      ∀ n : ℕ,
        (∏ i ∈ Finset.range n, (1 + delta i)) ≤ Real.exp (∑' i : ℕ, delta i) := by
    intro n
    exact le_trans (hprod_exp_bound n) (Real.exp_le_exp.mpr (hsum_bound n))
  have htsum_nonneg : 0 ≤ ∑' i : ℕ, delta i := by
    simpa using (hsum_bound 0)
  have hC_ge_one : 1 ≤ Real.exp (∑' i : ℕ, delta i) :=
    Real.one_le_exp htsum_nonneg
  have hM_bound_prod :
      ∀ n : ℕ, N ≤ n → M n ≤ M N * ∏ i ∈ Finset.range n, (1 + delta i) := by
    intro n hn
    refine Nat.le_induction (m := N)
      (P := fun n hn => M n ≤ M N * ∏ i ∈ Finset.range n, (1 + delta i)) ?base ?succ n hn
    · have hmul := mul_le_mul_of_nonneg_left (hprod_range_ge_one N) (le_of_lt (hM_pos N))
      simpa using hmul
    · intro n hn ih
      calc
        M (n + 1) ≤ (1 + delta n) * M n := hM_step n hn
        _ ≤ (1 + delta n) * (M N * ∏ i ∈ Finset.range n, (1 + delta i)) := by
          exact mul_le_mul_of_nonneg_left ih (by linarith [hdelta_pos n])
        _ = M N * ∏ i ∈ Finset.range (n + 1), (1 + delta i) := by
          rw [Finset.prod_range_succ]
          ring
  have hM_bound_exp :
      ∀ n : ℕ, N ≤ n → M n ≤ M N * Real.exp (∑' i : ℕ, delta i) := by
    intro n hn
    exact le_trans (hM_bound_prod n hn)
      (mul_le_mul_of_nonneg_left (hprod_bound n) (le_of_lt (hM_pos N)))
  let A : ℝ := M N * Real.exp (∑' i : ℕ, delta i)
  have hMN_le_A : M N ≤ A := by
    have hmul := mul_le_mul_of_nonneg_left hC_ge_one (le_of_lt (hM_pos N))
    simpa [A] using hmul
  have hmu_bound : ∀ n : ℕ, mu n ≤ A := by
    intro n
    by_cases hn : n ≤ N
    · exact le_trans (hmu_le_M hn) hMN_le_A
    · have hN_le_n : N ≤ n := by
        omega
      exact le_trans (hmu_le_M (Nat.le_refl n)) (by
        simpa [A] using hM_bound_exp n hN_le_n)
  rcases hmu_unbounded A with ⟨n, hn⟩
  exact (not_lt_of_ge (hmu_bound n)) hn

@[blueprint "lem:weighted-tail-bound-polynomial"
  (statement := /-- Let $x_k$ and $y_k$ be real sequences, let $\eta$ and $\tau$ be real
    numbers with $0\le \eta<\tau$, and assume that $x_k$ is non-decreasing and
    $0\le y_k\le (k+1)^\eta$ for every $k$. Then there is a constant $C>0$ such that,
    for every pair of natural numbers $Q\le R$, if
    $x_k\ge (k+1)^{1+\tau}$ for all $k\in[Q,R]$, then
    $\sum_{k=Q}^{R}y_k/x_k\le C\,x_Q^{-(\tau-\eta)/(1+\tau)}$. -/)
  (proof := /-- Split the interval into dyadic blocks according to the size of $x_k/x_Q$.
    The polynomial lower bound on $x_k$ bounds the number of indices in each block, while the
    upper bound on $y_k$ bounds the total numerator mass in that block. Summing the resulting
    geometric majorant gives the claimed estimate. -/)
  (title := /-- Polynomial weighted tail estimate -/)
  (latexEnv := "lemma")]
lemma weighted_tail_bound_polynomial
    (x y : ℕ → ℝ) (eta tau : ℝ)
    (heta_nonneg : 0 ≤ eta) (heta_tau : eta < tau)
    (hx_mono : Monotone x)
    (hy_nonneg : ∀ k : ℕ, 0 ≤ y k)
    (hy_bound : ∀ k : ℕ, y k ≤ (((k + 1 : ℕ) : ℝ) ^ eta)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ Q R : ℕ, Q ≤ R →
        (∀ k : ℕ, Q ≤ k → k ≤ R → (((k + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ x k) →
        (∑ k ∈ Finset.Icc Q R, y k / x k) ≤
          C / (x Q) ^ ((tau - eta) / (1 + tau)) := by
  sorry

@[blueprint "lem:weighted-tail-bound-exponential"
  (statement := /-- Let $\eta\ge 0$ and let $x,y:\mathbb{N}\to\mathbb{R}$.
    Assume that $x$ is non-decreasing, that $y_k\ge 0$ for every $k$, and that
    $y_k\le (k+1)^\eta$ for every $k$. Then there exists a constant $C>0$
    such that, for every pair of natural numbers $Q\le R$, if
    $x_k\ge \exp(k+1)$ for every $k\in[Q,R]$, then
    $\sum_{k=Q}^{R}y_k/x_k\le C(\log x_Q)^{1+\eta}/x_Q$. -/)
  (proof := /-- Use the same dyadic block decomposition as in the polynomial estimate. In a
    block where $x_k\le 2^{j+1}x_Q$, the exponential lower bound gives
    $k\ll j+\log x_Q$, hence the numerator contribution is at most a constant multiple of
    $(j+\log x_Q)^{1+\eta}$. The dyadic sum is then bounded by the stated logarithmic
    expression. -/)
  (title := /-- Exponential weighted tail estimate -/)
  (latexEnv := "lemma")]
lemma weighted_tail_bound_exponential
    (x y : ℕ → ℝ) (eta : ℝ)
    (heta_nonneg : 0 ≤ eta)
    (hx_mono : Monotone x)
    (hy_nonneg : ∀ k : ℕ, 0 ≤ y k)
    (hy_bound : ∀ k : ℕ, y k ≤ (((k + 1 : ℕ) : ℝ) ^ eta)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ Q R : ℕ, Q ≤ R →
        (∀ k : ℕ, Q ≤ k → k ≤ R → Real.exp ((k + 1 : ℕ) : ℝ) ≤ x k) →
        (∑ k ∈ Finset.Icc Q R, y k / x k) ≤
          C * (Real.log (x Q)) ^ (1 + eta) / x Q := by
  sorry

@[blueprint "lem:weighted-series-converges"
  (statement := /-- Under the polynomial lower bound in the weighted theorem, the weighted
    non-negative series is summable as a real series. -/)
  (proof := /-- Apply the polynomial tail estimate of
    \cref{lem:weighted-tail-bound-polynomial} to the weighted denominator windows and the
    numerator sequence. Since $\eta<\tau$, the comparison exponent is positive, and the tails
    are controlled by a convergent majorant. -/)
  (title := /-- Convergence of the weighted series -/)
  (latexEnv := "lemma")]
lemma weighted_series_converges
    {d W : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ}
    (hd : 0 < d)
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b)
    (hpoly : ∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
      (∀ n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a n)) :
    Summable (fun n : ℕ => (b n : ℝ) / weighted_window d w a n) := by
  sorry_using [weighted_tail_bound_polynomial]

@[blueprint "lem:weighted-partial-sums-integral"
  (statement := /-- If $W$ is the maximum weight, then for every $N$ the integer
    $D_N=\prod_{k\le N}a_k^W$ clears all denominators in the finite weighted partial sum
    through $N$. -/)
  (proof := /-- Each denominator window occurring in the partial sum uses only factors
    $a_k$ with $k\le N+d-1$ after the paper's shifted indexing. The source proof asserts that
    the corresponding factors divide the chosen product $D_N$ because every exponent is at most
    $W$; this divisibility is recorded here as the exact interface needed by Mahler's criterion. -/)
  (title := /-- Denominator divisibility for partial sums -/)
  (latexEnv := "lemma")]
lemma weighted_partial_sums_integral
    {d W : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (ha_pos : positive_nat_seq a) :
    ∀ N : ℕ,
      ∃ m : ℤ,
        (denominator_product W a N : ℚ) *
            (∑ n ∈ Finset.range (N + 1), (b n : ℚ) / weighted_window_rat d w a n) =
          (m : ℚ) := by
  sorry

@[blueprint "lem:weighted-local-peak"
  (statement := /-- Suppose $Q$ is a local multiplicative peak for
    $\mu_k=\log(a_k)/c^k$ on $[P,Q]$, and $c$ is the distinguished positive root of
    $P_w$. Then the product $(a_P\cdots a_Q)^W$ divided by the corresponding next weighted
    denominator window is at most a negative fractional power of $a_{Q+1}$. -/)
  (proof := /-- The root identity for $c$ rewrites
    $Wc^{d-1}$ as $(c-1)\sum_jw_jc^j$. Summing the resulting geometric inequality over
    $P\le k\le Q$ and using the local peak hypothesis bounds every earlier $\mu_k$ by
    $\mu_{Q+1}/(1+\delta_Q)$. The remaining deficit is at least
    $c^{Q+1}\mu_{Q+1}/(Q^2+1)$, and exponentiating gives the displayed estimate. -/)
  (title := /-- Local peak denominator gain -/)
  (latexEnv := "lemma")]
lemma weighted_local_peak
    {d W : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ} {c : ℝ} {P Q : ℕ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (hQ : P + d - 1 ≤ Q)
    (hpeak : ∀ k : ℕ, P ≤ k → k ≤ Q →
      Real.log (a k : ℝ) / c ^ k <
        (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
          (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) :
    ((∏ k ∈ Finset.Icc P Q, (a k : ℝ)) ^ W) /
        weighted_window d w a (Q + 1 - (d - 1)) ≤
      (a (Q + 1) : ℝ) ^ (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹)) := by
  sorry

@[blueprint "lem:weighted-tail-product-liminf-zero"
  (statement := /-- Under the hypotheses of the weighted theorem, the denominator multiplier
    times the tail satisfies
    $\liminf_N D_N\sum_{n>N}b_n/(a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}})=0$. -/)
  (proof := /-- The proof is the three-case argument of the source. The infinitely many peak
    indices are supplied by \cref{lem:borel-peak-set-infinite}. Case A uses
    \cref{lem:weighted-tail-bound-polynomial}; Case B uses
    \cref{lem:weighted-tail-bound-exponential} together with
    \cref{lem:weighted-local-peak}; Case C combines both tail estimates with the local peak
    inequality after selecting the first relevant local peak inside a long interval. -/)
  (title := /-- Vanishing liminf of normalized tails -/)
  (latexEnv := "lemma")]
lemma weighted_tail_product_liminf_zero
    {d W : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ} {c : ℝ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (hlast : last_weight_positive d w)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b)
    (ha_mono : Monotone a)
    (hpoly : ∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
      (∀ n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a n))
    (hgrowth : normalized_unbounded c a) :
    Filter.liminf
        (fun N : ℕ => (denominator_product W a N : ℝ) * weighted_tail d w a b N)
        Filter.atTop = 0 := by
  sorry_using [borel_peak_set_infinite, weighted_tail_bound_polynomial,
    weighted_tail_bound_exponential, weighted_local_peak]

@[blueprint "thm:erdos1051-general-irrationality"
  (statement := /-- Fix a positive integer $d$ and non-negative weights
    $w_0,\ldots,w_{d-1}$ with $w_{d-1}\ge1$. Let $W$ be their maximum, and let $c$ be the
    unique positive root of $P_w(X)=(X-1)\sum_jw_jX^j-WX^{d-1}$. If $a_n$ and $b_n$ are
    positive integer sequences, $a_n$ is non-decreasing, $b_n\le (n+1)^\eta$, the weighted
    denominator is at least $(n+1)^{1+\tau}$ for some $0<\eta<\tau$, and
    $a_n^{1/c^n}$ is unbounded, then the weighted series is irrational. -/)
  (proof := /-- The series converges by \cref{lem:weighted-series-converges}. The partial sums
    have integer multiples after applying the denominator multipliers by
    \cref{lem:weighted-partial-sums-integral}. If the sum were rational, then
    \cref{lem:mahler-criterion} would force a positive liminf for the normalized tails, but
    \cref{lem:weighted-tail-product-liminf-zero} gives liminf zero. This contradiction proves
    irrationality. -/)
  (title := /-- Weighted Erdős--Graham irrationality theorem -/)
  (latexEnv := "theorem")]
theorem erdos1051_general_irrationality
    {d W : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ} {c : ℝ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (hlast : last_weight_positive d w)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b)
    (ha_mono : Monotone a)
    (hpoly : ∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
      (∀ n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a n))
    (hgrowth : normalized_unbounded c a) :
    Irrational (weighted_series d w a b) := by
  sorry_using [mahler_criterion, weighted_series_converges, weighted_partial_sums_integral,
    weighted_tail_product_liminf_zero]

@[blueprint "lem:weighted-series-ones-eq-unweighted"
  (statement := /-- When every weight is $1$ and every numerator is $1$, the weighted series is
    the unweighted reciprocal window series. -/)
  (proof := /-- Expand both definitions. Each weighted window with all weights equal to $1$ is
    the corresponding unweighted window, and the numerator sequence is identically $1$. -/)
  (title := /-- Ones weights recover the unweighted series -/)
  (latexEnv := "lemma")]
lemma weighted_series_ones_eq_unweighted
    (d : ℕ) (a : ℕ → ℕ) :
    weighted_series d (fun _ : Fin d => 1) a (fun _ : ℕ => 1) = unweighted_series d a := by
  sorry

@[blueprint "lem:sharp-weights-are-one-fit-general"
  (statement := /-- Let $d$ be a positive natural number and let $\psi$ be the sharp base for
    $d$: $\psi>1$, $\psi^d=\psi^{d-1}+1$, and $\psi$ is the unique real number greater than
    $1$ satisfying this equation. Then the all-ones weight vector on $\operatorname{Fin}(d)$
    has maximum $1$, its last weight is positive, and $\psi$ is the unique positive root of
    the associated weighted polynomial with maximum weight $1$. -/)
  (proof := /-- By \cref{def:is-weight-maximum}, the all-ones weight vector has every entry
    at most $1$, and since $d>0$ the index $0\in \operatorname{Fin}(d)$ witnesses that the
    maximum value $1$ is attained. By \cref{def:last-weight-positive}, its last weight is
    positive because every entry is $1$. For the root assertion, unfold
    \cref{def:is-sharp-base, def:unique-positive-root, def:weight-polynomial}. The hypothesis
    gives $\psi>1$, $\psi^d=\psi^{d-1}+1$, and uniqueness of such roots above $1$. For any
    real $x$, the all-ones polynomial with maximum weight $1$ evaluates to
    $(x-1)\sum_{j=0}^{d-1}x^j-x^{d-1}=x^d-x^{d-1}-1$ by the finite geometric-sum identity.
    Hence $\psi$ is a root. Conversely, if $x>0$ is a root, the same identity gives
    $x^d=x^{d-1}+1$. The root equation also forces $x>1$: otherwise $x-1\le0$, the finite
    sum is nonnegative, and $x^{d-1}>0$, contradicting
    $(x-1)\sum_{j=0}^{d-1}x^j=x^{d-1}$. The uniqueness clause in
    \cref{def:is-sharp-base} then gives $x=\psi$. -/)
  (title := /-- Sharp equation as the all-ones weighted root equation -/)
  (latexEnv := "lemma")]
lemma sharp_weights_are_one_fit_general
    {d : ℕ} {psi : ℝ}
    (hd : 0 < d)
    (hpsi : is_sharp_base d psi) :
    is_weight_maximum d (fun _ : Fin d => 1) 1 ∧
      last_weight_positive d (fun _ : Fin d => 1) ∧
      unique_positive_root (weight_polynomial d (fun _ : Fin d => 1) 1) psi := by
  rcases hpsi with ⟨hpsi_gt, hpsi_eq, hpsi_unique⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold is_weight_maximum
    constructor
    · intro j
      simp
    · exact ⟨⟨0, hd⟩, rfl⟩
  · unfold last_weight_positive
    intro j hj
    simp
  · unfold unique_positive_root
    refine ⟨lt_trans zero_lt_one hpsi_gt, ?_, ?_⟩
    · rw [Polynomial.IsRoot.def]
      unfold weight_polynomial
      simp [Fin.sum_univ_eq_sum_range, mul_geom_sum, hpsi_eq]
    · intro x hx hroot
      apply hpsi_unique x ?_ ?_
      · by_contra hxle
        have hx_nonpos : x - 1 ≤ 0 := sub_nonpos.mpr (le_of_not_gt hxle)
        rw [Polynomial.IsRoot.def] at hroot
        unfold weight_polynomial at hroot
        have hpoly : (x - 1) * (∑ i : Fin d, x ^ i.val) - x ^ (d - 1) = 0 := by
          simpa [Fin.sum_univ_eq_sum_range] using hroot
        have hxpow_pos : 0 < x ^ (d - 1) := pow_pos hx _
        have hsum_nonneg : 0 ≤ ∑ i : Fin d, x ^ i.val := by
          exact Finset.sum_nonneg (fun i hi => pow_nonneg (le_of_lt hx) _)
        have hprod_nonpos : (x - 1) * (∑ i : Fin d, x ^ i.val) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hx_nonpos hsum_nonneg
        have hprod_pos : 0 < (x - 1) * (∑ i : Fin d, x ^ i.val) := by
          linarith
        exact not_lt_of_ge hprod_nonpos hprod_pos
      · rw [Polynomial.IsRoot.def] at hroot
        unfold weight_polynomial at hroot
        have hpoly : (x - 1) * (∑ i : Fin d, x ^ i.val) - x ^ (d - 1) = 0 := by
          simpa [Fin.sum_univ_eq_sum_range] using hroot
        have hgeom : (x - 1) * (∑ i : Fin d, x ^ i.val) = x ^ d - 1 := by
          simpa [Fin.sum_univ_eq_sum_range] using mul_geom_sum x d
        linarith

@[blueprint "lem:sharp-growth-gives-general-bounds"
  (statement := /-- Under the sharp growth hypothesis for a non-decreasing positive integer
    sequence, the all-ones weighted denominators satisfy the polynomial lower bound needed in
    the weighted theorem, with numerator sequence identically $1$. -/)
  (proof := /-- The source proof treats this as automatic: the normalized growth tending to
    infinity gives eventual domination of every polynomial, and the finite initial block is
    absorbed in the passage to the weighted theorem. This is precisely the finite-prefix step
    isolated here. -/)
  (title := /-- Sharp growth supplies the weighted polynomial hypotheses -/)
  (latexEnv := "lemma")]
lemma sharp_growth_gives_general_bounds
    {d : ℕ} {psi : ℝ} {a : ℕ → ℕ}
    (hd : 0 < d)
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (hgrowth : Filter.Tendsto (fun n : ℕ => normalized_by psi a n) Filter.atTop Filter.atTop) :
    ∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
      (∀ n : ℕ, (1 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
      (∀ n : ℕ,
        (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤
          weighted_window d (fun _ : Fin d => 1) a n) := by
  sorry

@[blueprint "lem:sharp-irrationality-d-one-external"
  (statement := /-- In the case $d=1$, the sharp irrationality conclusion follows from the
    external theorem of Erdős cited by the source. -/)
  (proof := /-- The source does not prove this case. It cites Erdős's theorem for
    $\sum_n1/a_n$, which applies when $d=1$ because the sharp base is $2$. -/)
  (title := /-- The external d=1 irrationality case -/)
  (latexEnv := "lemma")]
lemma sharp_irrationality_d_one_external
    {psi : ℝ} {a : ℕ → ℕ}
    (hpsi : is_sharp_base 1 psi)
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (hgrowth : Filter.Tendsto (fun n : ℕ => normalized_by psi a n) Filter.atTop Filter.atTop) :
    Irrational (unweighted_series 1 a) := by
  sorry

@[blueprint "lem:sharp-irrationality-d-ge-two-from-general"
  (statement := /-- For $d\ge2$, the sharp irrationality statement is the all-ones special
    case of the weighted theorem. -/)
  (proof := /-- Use \cref{lem:sharp-weights-are-one-fit-general} to identify the all-ones
    polynomial root data, \cref{lem:sharp-growth-gives-general-bounds} to supply the weighted
    lower-bound hypotheses, and \cref{thm:erdos1051-general-irrationality} with numerator
    sequence identically $1$. Finally, \cref{lem:weighted-series-ones-eq-unweighted} converts
    the resulting weighted series into the unweighted series. -/)
  (title := /-- The d at least two sharp irrationality reduction -/)
  (latexEnv := "lemma")]
lemma sharp_irrationality_d_ge_two_from_general
    {d : ℕ} {psi : ℝ} {a : ℕ → ℕ}
    (hd : 2 ≤ d)
    (hpsi : is_sharp_base d psi)
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (hgrowth : Filter.Tendsto (fun n : ℕ => normalized_by psi a n) Filter.atTop Filter.atTop) :
    Irrational (unweighted_series d a) := by
  sorry_using [sharp_weights_are_one_fit_general, sharp_growth_gives_general_bounds,
    erdos1051_general_irrationality, weighted_series_ones_eq_unweighted]

@[blueprint "thm:erdos1051-sharp-irrationality"
  (statement := /-- Fix a positive integer $d$ and let $\psi>1$ be the unique solution of
    $\psi^d=\psi^{d-1}+1$. If $a_n$ is a non-decreasing sequence of positive integers and
    $a_n^{1/\psi^n}\to\infty$, then
    $\sum_{n\ge0}1/(a_n\cdots a_{n+d-1})$ is irrational. -/)
  (proof := /-- Split into the case $d=1$ and the case $d\ge2$. The first is
    \cref{lem:sharp-irrationality-d-one-external}; the second is
    \cref{lem:sharp-irrationality-d-ge-two-from-general}. These two cases exhaust the
    positive integers $d$. -/)
  (title := /-- Sharp irrationality for unweighted windows -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_irrationality
    {d : ℕ} {psi : ℝ} {a : ℕ → ℕ}
    (hd : 0 < d)
    (hpsi : is_sharp_base d psi)
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (hgrowth : Filter.Tendsto (fun n : ℕ => normalized_by psi a n) Filter.atTop Filter.atTop) :
    Irrational (unweighted_series d a) := by
  sorry_using [sharp_irrationality_d_one_external, sharp_irrationality_d_ge_two_from_general]

@[blueprint "lem:intervals-contain-rational"
  (statement := /-- Every non-degenerate real interval contains a rational number. -/)
  (proof := /-- This is the density of $\mathbb Q$ in $\mathbb R$, applied to the open
    interval $(x,y)$. -/)
  (title := /-- Rational point in an interval -/)
  (latexEnv := "lemma")]
lemma intervals_contain_rational {x y : ℝ} (hxy : x < y) :
    ∃ q : ℚ, x < (q : ℝ) ∧ (q : ℝ) < y := by
  sorry

@[blueprint "lem:negative-interval-construction"
  (statement := /-- Let $\beta_n\le\gamma_n$ be admissible integer intervals satisfying the
    convergence, separation, and growth hypotheses of the source's interval lemma. Then one can
    choose $a_n\in[\beta_n,\gamma_n]$ so that the corresponding weighted series with numerator
    $1$ is rational. -/)
  (proof := /-- The source proves that the set of all such sums is a finite union of
    non-degenerate closed intervals. The non-degeneracy and \cref{lem:intervals-contain-rational}
    give a rational point in one of these intervals, and the nested interval construction chooses
    a sequence $a_n$ representing that point. -/)
  (title := /-- Interval construction of rational sums -/)
  (latexEnv := "lemma")]
lemma negative_interval_construction
    {d : ℕ} {w : Fin d → ℕ} {beta gamma : ℕ → ℕ}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : ℕ => (weighted_window d w beta n)⁻¹))
    (hsep : Filter.Tendsto
      (fun n : ℕ => (beta n : ℝ) / (gamma n : ℝ)) Filter.atTop (𝓝 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    ∃ a : ℕ → ℕ,
      positive_nat_seq a ∧
      (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
      rational_real (weighted_series d w a (fun _ : ℕ => 1)) := by
  sorry_using [intervals_contain_rational]

@[blueprint "lem:negative-floor-sequences-for-sharp"
  (statement := /-- For $d\ge2$, $C>1$, and the sharp base $\psi$, the floor sequences
    $\beta_n=\lfloor C^{\psi^n+n^2+1}\rfloor$ and
    $\gamma_n=\lfloor C^{\psi^n+n^2+n}\rfloor$ satisfy the hypotheses of the interval
    construction for the all-ones weights and force every sequence between them to have
    normalized growth limit $C$. -/)
  (proof := /-- The source verifies the summability, separation, and growth conditions by
    substituting the displayed floor sequences. The exponent calculation uses the sharp equation
    for $\psi$, and the floor errors are absorbed into the stated $O(n)$ term. -/)
  (title := /-- Floor sequences for the sharp construction -/)
  (latexEnv := "lemma")]
lemma negative_floor_sequences_for_sharp
    {d : ℕ} {psi C : ℝ}
    (hd : 2 ≤ d)
    (hpsi : is_sharp_base d psi)
    (hC : 1 < C) :
    ∃ beta gamma : ℕ → ℕ,
      interval_admissible beta gamma ∧
      Summable (fun n : ℕ => (weighted_window d (fun _ : Fin d => 1) beta n)⁻¹) ∧
      Filter.Tendsto
        (fun n : ℕ => (beta n : ℝ) / (gamma n : ℝ)) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto
        (negative_condition_term d (fun _ : Fin d => 1) beta gamma) Filter.atTop Filter.atTop ∧
      ∀ a : ℕ → ℕ,
        (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) →
          Filter.Tendsto (fun n : ℕ => normalized_by psi a n) Filter.atTop (𝓝 C) := by
  sorry

@[blueprint "lem:finite-prefix-modification-preserves-rationality"
  (statement := /-- If two positive integer sequences agree from some point onward, then
    changing from one to the other alters a finite-window reciprocal series by only finitely
    many rational terms. Consequently rationality of the series is preserved. -/)
  (proof := /-- The two series have identical tails after a finite index depending only on
    the agreement point and the window length. Their difference is therefore a finite sum of
    rational numbers, so rationality is unchanged. -/)
  (title := /-- Finite prefix changes preserve rationality -/)
  (latexEnv := "lemma")]
lemma finite_prefix_modification_preserves_rationality
    {d : ℕ} {w : Fin d → ℕ} {a a' : ℕ → ℕ}
    (ha_pos : positive_nat_seq a)
    (ha'_pos : positive_nat_seq a')
    (htail : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a' n = a n)
    (hrat : rational_real (weighted_series d w a (fun _ : ℕ => 1))) :
    rational_real (weighted_series d w a' (fun _ : ℕ => 1)) := by
  sorry

@[blueprint "lem:sharp-rationality-d-one-sylvester"
  (statement := /-- For $d=1$, the rational sharpness example is supplied by the Sylvester
    sequence construction cited in the source. -/)
  (proof := /-- The source does not reproduce this construction. It cites the classical
    Sylvester sequence, which gives a strictly increasing positive integer sequence with the
    required finite normalized limit and rational reciprocal sum. -/)
  (title := /-- The external d=1 rationality construction -/)
  (latexEnv := "lemma")]
lemma sharp_rationality_d_one_sylvester
    {psi C : ℝ}
    (hpsi : is_sharp_base 1 psi)
    (hC : 1 < C) :
    ∃ a : ℕ → ℕ,
      positive_nat_seq a ∧ StrictMono a ∧
      Filter.Tendsto (fun n : ℕ => normalized_by psi a n) Filter.atTop (𝓝 C) ∧
      rational_real (unweighted_series 1 a) := by
  sorry

@[blueprint "lem:sharp-rationality-d-ge-two-construction"
  (statement := /-- For $d\ge2$, the interval construction gives a strictly increasing
    positive integer sequence with normalized growth limit $C$ and rational unweighted window
    sum. -/)
  (proof := /-- Choose the floor sequences supplied by
    \cref{lem:negative-floor-sequences-for-sharp}. Apply
    \cref{lem:negative-interval-construction} to obtain a sequence between them whose all-ones
    weighted series is rational. Modify its finite initial block to make it strictly increasing;
    \cref{lem:finite-prefix-modification-preserves-rationality} preserves rationality, and
    \cref{lem:weighted-series-ones-eq-unweighted} identifies the weighted and unweighted sums. -/)
  (title := /-- The d at least two rationality construction -/)
  (latexEnv := "lemma")]
lemma sharp_rationality_d_ge_two_construction
    {d : ℕ} {psi C : ℝ}
    (hd : 2 ≤ d)
    (hpsi : is_sharp_base d psi)
    (hC : 1 < C) :
    ∃ a : ℕ → ℕ,
      positive_nat_seq a ∧ StrictMono a ∧
      Filter.Tendsto (fun n : ℕ => normalized_by psi a n) Filter.atTop (𝓝 C) ∧
      rational_real (unweighted_series d a) := by
  sorry_using [negative_floor_sequences_for_sharp, negative_interval_construction,
    finite_prefix_modification_preserves_rationality, weighted_series_ones_eq_unweighted]

@[blueprint "thm:erdos1051-sharp-rationality"
  (statement := /-- Fix a positive integer $d$ and let $\psi>1$ be the unique solution of
    $\psi^d=\psi^{d-1}+1$. For every $C>1$, there exists a strictly increasing sequence of
    positive integers $a_n$ such that $a_n^{1/\psi^n}\to C$ and
    $\sum_{n\ge0}1/(a_n\cdots a_{n+d-1})$ is rational. -/)
  (proof := /-- Split into $d=1$ and $d\ge2$. The first case is
    \cref{lem:sharp-rationality-d-one-sylvester}. The second case is
    \cref{lem:sharp-rationality-d-ge-two-construction}. These cases cover every positive
    integer $d$. -/)
  (title := /-- Sharp rational examples -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_rationality
    {d : ℕ} {psi C : ℝ}
    (hd : 0 < d)
    (hpsi : is_sharp_base d psi)
    (hC : 1 < C) :
    ∃ a : ℕ → ℕ,
      positive_nat_seq a ∧ StrictMono a ∧
      Filter.Tendsto (fun n : ℕ => normalized_by psi a n) Filter.atTop (𝓝 C) ∧
      rational_real (unweighted_series d a) := by
  sorry_using [sharp_rationality_d_one_sylvester, sharp_rationality_d_ge_two_construction]

@[blueprint "lem:golden-sharp-base"
  (statement := /-- There exists a sharp base for $d=2$; it is the golden ratio
    $(1+\sqrt5)/2$. -/)
  (proof := /-- The number $(1+\sqrt5)/2$ is greater than $1$, satisfies
    $\psi^2=\psi+1$, and is the unique solution above $1$ of that quadratic equation. -/)
  (title := /-- The d=2 sharp base -/)
  (latexEnv := "lemma")]
lemma golden_sharp_base :
    ∃ psi : ℝ, is_sharp_base 2 psi := by
  sorry

@[blueprint "lem:original-liminf-implies-sharp-growth"
  (statement := /-- Let $\psi$ be the sharp base for $d=2$. If
    $\liminf_n a_n^{1/2^n}>1$, then $a_n^{1/\psi^n}\to\infty$. -/)
  (proof := /-- Since $\psi<2$, the exponent ratio $(2/\psi)^n$ tends to infinity. The
    liminf hypothesis gives an eventual lower bound $a_n^{1/2^n}\ge 1+\epsilon$, and raising
    this lower bound to the power $(2/\psi)^n$ forces $a_n^{1/\psi^n}$ to tend to infinity. -/)
  (title := /-- Base change from two to the golden ratio -/)
  (latexEnv := "lemma")]
lemma original_liminf_implies_sharp_growth
    {psi : ℝ} {a : ℕ → ℕ}
    (hpsi : is_sharp_base 2 psi)
    (ha_pos : positive_nat_seq a)
    (hliminf :
      1 < Filter.liminf (fun n : ℕ => normalized_by (2 : ℝ) a n) Filter.atTop) :
    Filter.Tendsto (fun n : ℕ => normalized_by psi a n) Filter.atTop Filter.atTop := by
  sorry

@[blueprint "thm:erdos-graham-question"
  (statement := /-- If $a_0<a_1<a_2<\cdots$ is a strictly increasing sequence of positive
    integers and $\liminf_n a_n^{1/2^n}>1$, then
    $\sum_{n\ge0}1/(a_na_{n+1})$ is irrational. This is the zero-indexed form of the original
    Erdős--Graham question. -/)
  (proof := /-- Choose the $d=2$ sharp base using \cref{lem:golden-sharp-base}. The liminf
    hypothesis implies the corresponding sharp growth condition by
    \cref{lem:original-liminf-implies-sharp-growth}. Applying
    \cref{thm:erdos1051-sharp-irrationality} with $d=2$ gives irrationality of the two-term
    reciprocal series. -/)
  (title := /-- Erdős--Graham question -/)
  (latexEnv := "theorem")]
theorem erdos_graham_question
    {a : ℕ → ℕ}
    (ha_pos : positive_nat_seq a)
    (ha_strict : StrictMono a)
    (hliminf :
      1 < Filter.liminf (fun n : ℕ => normalized_by (2 : ℝ) a n) Filter.atTop) :
    Irrational (unweighted_series 2 a) := by
  sorry_using [golden_sharp_base, original_liminf_implies_sharp_growth,
    erdos1051_sharp_irrationality]
