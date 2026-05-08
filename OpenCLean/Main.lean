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
  (statement := /-- Let $z:\mathbb N\to\mathbb Q$, let $D:\mathbb N\to\mathbb N$, and let
    $S\in\mathbb R$. Assume that $z_n\ge0$ for every $n$, that
    $\{n\in\mathbb N:0<z_n\}$ is infinite, that the real series
    $\sum_{n=0}^\infty z_n$ has sum $S$, that $D_N>0$ for every $N$, and that
    $D_N\sum_{n=0}^N z_n$ is an integer for every $N$. If $S$ is rational, then there is
    an $\epsilon>0$ such that, for all sufficiently large $N$,
    \[
      \epsilon\le D_N\left(S-\sum_{n=0}^N z_n\right).
    \] -/)
  (proof := /-- By \cref{def:rational-real}, choose $q\in\mathbb Q$ whose image in
    $\mathbb R$ is $S$, and write $q=p/q_0$ in lowest terms with $q_0>0$. Set
    $\epsilon=q_0^{-1}$. Fix $N\in\mathbb N$, and choose $m\in\mathbb Z$ such that
    $D_N\sum_{n=0}^N z_n=m$. The shifted-tail identity for the convergent real series gives
    
    \[
      S-\sum_{n=0}^N z_n=\sum_{j=0}^\infty z_{j+N+1}.
    \]
    
    All terms in this tail are non-negative, and the infinite set of positive terms contains
    some $k>N$, so the tail is strictly positive. Let $r=D_Nq-m\in\mathbb Q$. Casting the
    integrality identity to $\mathbb R$ shows that $r$ is exactly
    $D_N(S-\sum_{n=0}^N z_n)$, hence $r>0$. Multiplying by $q_0$ gives the integer
    $D_Np-mq_0$; since $r>0$, this integer is positive and therefore at least $1$.
    Consequently $r\ge q_0^{-1}=\epsilon$. This argument works for every $N$, so the same
    lower bound holds eventually. -/)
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
    ∃ epsilon : ℝ, 0 < epsilon ∧
      (∀ᶠ (N : ℕ) in Filter.atTop,
        epsilon ≤
          (D N : ℝ) * (S - ∑ n ∈ Finset.range (N + 1), (z n : ℝ))) := by
  classical
  rcases hS_rat with ⟨q, hqS⟩
  refine ⟨((q.den : ℝ)⁻¹), ?_, Filter.Eventually.of_forall ?_⟩
  · exact inv_pos.mpr (by exact_mod_cast q.den_pos)
  · intro N
    rcases hpartial_int N with ⟨m, hm⟩
    let partialQ : ℚ := ∑ n ∈ Finset.range (N + 1), z n
    let partialR : ℝ := ∑ n ∈ Finset.range (N + 1), (z n : ℝ)
    let r : ℚ := (D N : ℚ) * q - (m : ℚ)
    have hmR : (D N : ℝ) * partialR = (m : ℝ) := by
      have hmR' : (((D N : ℚ) * partialQ : ℚ) : ℝ) = (m : ℝ) := by
        exact_mod_cast hm
      simpa [partialQ, partialR] using hmR'
    have hr_eq : (r : ℝ) = (D N : ℝ) * (S - partialR) := by
      calc
        (r : ℝ) = (D N : ℝ) * (q : ℝ) - (m : ℝ) := by simp [r]
        _ = (D N : ℝ) * (q : ℝ) - (D N : ℝ) * partialR := by rw [hmR]
        _ = (D N : ℝ) * ((q : ℝ) - partialR) := by ring
        _ = (D N : ℝ) * (S - partialR) := by rw [hqS]
    have htail_hasSum :
        HasSum (fun n : ℕ => (z (n + (N + 1)) : ℝ)) (S - partialR) := by
      rw [hasSum_nat_add_iff (f := fun n : ℕ => (z n : ℝ)) (g := S - partialR)
        (k := N + 1)]
      simpa [partialR, sub_add_cancel] using hsum
    have htail_pos : 0 < S - partialR := by
      rw [← htail_hasSum.tsum_eq]
      rcases hz_pos_inf.exists_gt N with ⟨k, hk, hkgt⟩
      refine Summable.tsum_pos htail_hasSum.summable ?_ (k - (N + 1)) ?_
      · intro n
        exact_mod_cast hz_nonneg (n + (N + 1))
      · have hk_pos : 0 < (z k : ℝ) := by
          exact_mod_cast (by simpa using hk : 0 < z k)
        have hk_index : k - (N + 1) + (N + 1) = k := by
          omega
        simpa [hk_index] using hk_pos
    have hsum_lt : partialR < S := sub_pos.mp htail_pos
    have hr_pos_real : 0 < (r : ℝ) := by
      rw [hr_eq]
      exact mul_pos (by exact_mod_cast hD_pos N) (sub_pos.mpr hsum_lt)
    have hr_pos : 0 < r := by
      exact_mod_cast hr_pos_real
    let k : ℤ := (D N : ℤ) * q.num - m * (q.den : ℤ)
    have hden_pos_q : 0 < (q.den : ℚ) := by
      exact_mod_cast q.den_pos
    have hden_mul : (q.den : ℚ) * r = (k : ℚ) := by
      calc
        (q.den : ℚ) * r = (D N : ℚ) * ((q.den : ℚ) * q) - (m : ℚ) * (q.den : ℚ) := by
          dsimp [r]
          ring
        _ = (D N : ℚ) * (q.num : ℚ) - (m : ℚ) * (q.den : ℚ) := by
          rw [Rat.den_mul_eq_num]
        _ = (k : ℚ) := by
          norm_num [k]
    have hk_pos_rat : 0 < (k : ℚ) := by
      rw [← hden_mul]
      exact mul_pos hden_pos_q hr_pos
    have hk_pos_int : 0 < k := by
      exact_mod_cast hk_pos_rat
    have hk_one_le_int : (1 : ℤ) ≤ k := by
      omega
    have hk_one_le_rat : (1 : ℚ) ≤ (k : ℚ) := by
      exact_mod_cast hk_one_le_int
    have hmainQ : (1 : ℚ) / (q.den : ℚ) ≤ r := by
      rw [div_le_iff₀ hden_pos_q]
      calc
        (1 : ℚ) ≤ (k : ℚ) := hk_one_le_rat
        _ = r * (q.den : ℚ) := by
          rw [← hden_mul]
          ring
    have hmainR : (((1 : ℚ) / (q.den : ℚ) : ℚ) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hmainQ
    calc
      (q.den : ℝ)⁻¹ = (((1 : ℚ) / (q.den : ℚ) : ℚ) : ℝ) := by simp [one_div]
      _ ≤ (r : ℝ) := hmainR
      _ = (D N : ℝ) * (S - ∑ n ∈ Finset.range (N + 1), (z n : ℝ)) := by
        simpa [partialR] using hr_eq

@[blueprint "lem:borel-peak-set-infinite"
  (statement := /-- Let $\delta,\mu:\mathbb N\to\mathbb R$. Assume that
    $0<\delta_n$ and $0<\mu_n$ for every $n\in\mathbb N$, that
    $\sum_{n=0}^\infty \delta_n$ converges, and that $\mu$ is unbounded above, i.e. for every
    $A\in\mathbb R$ there is an $n\in\mathbb N$ with $A<\mu_n$. Then the set of
    $m\in\mathbb N$ such that, for every $k\in\mathbb N$, $k\le m$ implies
    $(1+\delta_m)\mu_k<\mu_{m+1}$, is infinite. -/)
  (proof := /-- It is enough to prove that for every $N\in\mathbb N$ there is a peak
    $m>N$. Fix $N$ and suppose no such $m$ exists. Put
    $B=\sum_{k=0}^{N+1}\mu_k$. An induction on $n$ proves that, for every $n\in\mathbb N$,
    \[
      \mu_n\le B\prod_{i=N+1}^{n-1}(1+\delta_i).
    \]
    If $n\le N+1$, this follows because $\mu_n$ is one of the non-negative summands of $B$.
    If $n>N+1$, failure of the peak condition at $n-1$ gives some $k\le n-1$ such that
    $\mu_n\le (1+\delta_{n-1})\mu_k$. The induction hypothesis bounds $\mu_k$ by the
    preceding product, and positivity of the factors $1+\delta_i$ lets this product be
    enlarged up to $n-1$; multiplying by $1+\delta_{n-1}$ gives the displayed bound for
    $n$. Finally, $1+x\le e^x$ gives
    $\prod_{i=N+1}^{n-1}(1+\delta_i)\le\exp(\sum_{i=N+1}^{n-1}\delta_i)$, while the
    non-negative finite subsums of the summable series $\sum_i\delta_i$ are bounded by its
    total sum. Hence every $\mu_n$ is at most $B\exp(\sum_i\delta_i)$, contradicting the
    hypothesis that $\mu$ is unbounded above. -/)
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
  rw [Set.infinite_iff_exists_gt]
  intro N
  by_contra hnone
  have hno : ∀ m : ℕ,
      N < m → ¬ ∀ k : ℕ, k ≤ m → (1 + delta m) * mu k < mu (m + 1) := by
    intro m hm hpeak
    exact hnone ⟨m, hpeak, hm⟩
  let B : ℝ := (∑ k ∈ Finset.range (N + 2), mu k)
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    exact Finset.sum_nonneg fun k hk => le_of_lt (hmu_pos k)
  have hmu_bound_prod : ∀ n : ℕ,
      mu n ≤ B * ∏ i ∈ Finset.Ico (N + 1) n, (1 + delta i) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n ≤ N + 1
    · have hnmem : n ∈ Finset.range (N + 2) := by
        simp [Finset.mem_range]
        omega
      have hmu_le_B : mu n ≤ B := by
        dsimp [B]
        exact Finset.single_le_sum (fun k hk => le_of_lt (hmu_pos k)) hnmem
      have hprod_ge_one : (1 : ℝ) ≤ ∏ i ∈ Finset.Ico (N + 1) n, (1 + delta i) := by
        exact Finset.one_le_prod _ fun i => by linarith [hdelta_pos i]
      have hB_le : B ≤ B * ∏ i ∈ Finset.Ico (N + 1) n, (1 + delta i) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_left hprod_ge_one hB_nonneg
      exact hmu_le_B.trans hB_le
    · have hN_lt_pred : N < n - 1 := by omega
      have hnot := hno (n - 1) hN_lt_pred
      push_neg at hnot
      obtain ⟨k, hk_le, hkineq⟩ := hnot
      have hpred_succ : (n - 1) + 1 = n := by omega
      have hkineq' : mu n ≤ (1 + delta (n - 1)) * mu k := by
        simpa [hpred_succ] using hkineq
      have hk_lt_n : k < n := by omega
      have hk_bound := ih k hk_lt_n
      have hprod_subset :
          Finset.Ico (N + 1) k ⊆ Finset.Ico (N + 1) (n - 1) := by
        exact Finset.Ico_subset_Ico_right hk_le
      have hprod_mono :
          (∏ i ∈ Finset.Ico (N + 1) k, (1 + delta i)) ≤
            ∏ i ∈ Finset.Ico (N + 1) (n - 1), (1 + delta i) := by
        have hs_nonneg :
            0 ≤ ∏ i ∈ Finset.Ico (N + 1) k, (1 + delta i) := by
          exact Finset.prod_nonneg fun i hi => by linarith [hdelta_pos i]
        have hdiff_ge_one :
            (1 : ℝ) ≤
              ∏ i ∈ Finset.Ico (N + 1) (n - 1) \ Finset.Ico (N + 1) k,
                (1 + delta i) := by
          exact Finset.one_le_prod _ fun i => by linarith [hdelta_pos i]
        calc
          (∏ i ∈ Finset.Ico (N + 1) k, (1 + delta i)) ≤
              (∏ i ∈ Finset.Ico (N + 1) (n - 1) \ Finset.Ico (N + 1) k,
                (1 + delta i)) *
                ∏ i ∈ Finset.Ico (N + 1) k, (1 + delta i) := by
            simpa [one_mul] using mul_le_mul_of_nonneg_right hdiff_ge_one hs_nonneg
          _ = ∏ i ∈ Finset.Ico (N + 1) (n - 1), (1 + delta i) := by
            exact Finset.prod_sdiff hprod_subset
      have hk_bound_pred :
          mu k ≤ B * ∏ i ∈ Finset.Ico (N + 1) (n - 1), (1 + delta i) := by
        exact hk_bound.trans (mul_le_mul_of_nonneg_left hprod_mono hB_nonneg)
      have hfactor_nonneg : 0 ≤ 1 + delta (n - 1) := by
        linarith [hdelta_pos (n - 1)]
      have hstep :
          (1 + delta (n - 1)) * mu k ≤
            (1 + delta (n - 1)) *
              (B * ∏ i ∈ Finset.Ico (N + 1) (n - 1), (1 + delta i)) := by
        exact mul_le_mul_of_nonneg_left hk_bound_pred hfactor_nonneg
      have hle_left : N + 1 ≤ n - 1 := by omega
      have hIco :
          Finset.Ico (N + 1) n = insert (n - 1) (Finset.Ico (N + 1) (n - 1)) := by
        simpa [hpred_succ] using
          (Nat.Ico_succ_right_eq_insert_Ico (a := N + 1) (b := n - 1) hle_left)
      have hprod_succ :
          (∏ i ∈ Finset.Ico (N + 1) n, (1 + delta i)) =
            (1 + delta (n - 1)) *
              ∏ i ∈ Finset.Ico (N + 1) (n - 1), (1 + delta i) := by
        rw [hIco, Finset.prod_insert]
        simp
      have htarget :
          (1 + delta (n - 1)) *
              (B * ∏ i ∈ Finset.Ico (N + 1) (n - 1), (1 + delta i)) =
            B * ∏ i ∈ Finset.Ico (N + 1) n, (1 + delta i) := by
        rw [hprod_succ]
        ring
      exact hkineq'.trans (hstep.trans_eq htarget)
  have hprod_le_exp : ∀ n : ℕ,
      (∏ i ∈ Finset.Ico (N + 1) n, (1 + delta i)) ≤ Real.exp (∑' i : ℕ, delta i) := by
    intro n
    have hprod_exp :
        (∏ i ∈ Finset.Ico (N + 1) n, (1 + delta i)) ≤
          Real.exp (∑ i ∈ Finset.Ico (N + 1) n, delta i) := by
      calc
        (∏ i ∈ Finset.Ico (N + 1) n, (1 + delta i)) ≤
            ∏ i ∈ Finset.Ico (N + 1) n, Real.exp (delta i) := by
          exact Finset.prod_le_prod
            (fun i hi => by linarith [hdelta_pos i])
            (fun i hi => by simpa [add_comm] using Real.add_one_le_exp (delta i))
        _ = Real.exp (∑ i ∈ Finset.Ico (N + 1) n, delta i) := by
          exact (Real.exp_sum (Finset.Ico (N + 1) n) delta).symm
    have hsum_le : (∑ i ∈ Finset.Ico (N + 1) n, delta i) ≤ ∑' i : ℕ, delta i := by
      exact hdelta_sum.sum_le_tsum (Finset.Ico (N + 1) n) fun i hi => le_of_lt (hdelta_pos i)
    exact hprod_exp.trans (Real.exp_le_exp.mpr hsum_le)
  let C : ℝ := B * Real.exp (∑' i : ℕ, delta i)
  have hmu_bound : ∀ n : ℕ, mu n ≤ C := by
    intro n
    dsimp [C]
    exact (hmu_bound_prod n).trans
      (mul_le_mul_of_nonneg_left (hprod_le_exp n) hB_nonneg)
  obtain ⟨n, hn⟩ := hmu_unbounded C
  exact not_lt_of_ge (hmu_bound n) hn

@[blueprint "lem:weighted-tail-polynomial-condensation"
  (statement := /-- Let $x_k$ and $y_k$ be real sequences, and let $\eta$ and $\tau$ be
    real numbers with $0\le \eta<\tau$. Suppose that $0\le y_k\le (k+1)^\eta$ for
    every $k$. Then there is a constant $C>0$ such that, for every real number
    $A\ge 1$ and every interval $[Q,R]$ of natural numbers with $Q\le R$, if $x_k$
    is at least both $A$ and $(k+1)^{1+\tau}$ throughout the interval, then
    $\sum_{k=Q}^{R}y_k/x_k\le C A^{-(\tau-\eta)/(1+\tau)}$. -/)
  (proof := /-- Put $d=\tau-\eta$, $\beta=1+\tau$, and
    $p=d/\beta$. For a fixed $A\ge 1$, set
    $K=\lceil A^{1/\beta}\rceil$. Split the finite interval into the indices with
    $k+1\le K$ and their complement. On the first part, $x_k\ge A$ and
    $y_k\le (k+1)^\eta\le K^\eta$; the number of such indices is at most $K$, and
    $K\le 2A^{1/\beta}$, so this contribution is bounded by
    $2^{\eta+1}A^{-p}$. On the second part, $x_k\ge (k+1)^{1+\tau}$, hence
    $y_k/x_k\le (k+1)^{-(1+d)}$. This decreasing tail is bounded by the integral of
    $t^{-(1+d)}$ from $K$ to the endpoint, which is at most $K^{-d}/d$, and
    $K\ge A^{1/\beta}$ gives $K^{-d}/d\le d^{-1}A^{-p}$. Thus the whole sum is at
    most $(2^{\eta+1}+d^{-1})A^{-p}$, which is the claimed estimate. -/)
  (title := /-- Polynomial condensation tail estimate -/)
  (latexEnv := "lemma")]
lemma weighted_tail_polynomial_condensation
    (x y : ℕ → ℝ) (eta tau : ℝ)
    (heta_nonneg : 0 ≤ eta) (heta_tau : eta < tau)
    (hy_nonneg : ∀ k : ℕ, 0 ≤ y k)
    (hy_bound : ∀ k : ℕ, y k ≤ (((k + 1 : ℕ) : ℝ) ^ eta)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ A : ℝ, 1 ≤ A →
      ∀ Q R : ℕ, Q ≤ R →
        (∀ k : ℕ, Q ≤ k → k ≤ R →
          max A ((((k + 1 : ℕ) : ℝ) ^ (1 + tau))) ≤ x k) →
        (∑ k ∈ Finset.Icc Q R, y k / x k) ≤
          C / A ^ ((tau - eta) / (1 + tau)) := by
  classical
  let d : ℝ := tau - eta
  let beta : ℝ := 1 + tau
  let p : ℝ := d / beta
  have hd_pos : 0 < d := by
    dsimp [d]
    linarith
  have hbeta_pos : 0 < beta := by
    dsimp [beta]
    linarith
  have hbeta_ne : beta ≠ 0 := ne_of_gt hbeta_pos
  have hp_nonneg : 0 ≤ p := by
    dsimp [p]
    positivity
  let C : ℝ := 2 ^ (eta + 1) + 1 / d
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC_pos, ?_⟩
  intro A hA Q R hQR hx
  let root : ℝ := A ^ (1 / beta)
  let K : ℕ := Nat.ceil root
  let s : Finset ℕ := Finset.Icc Q R
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hA_nonneg : 0 ≤ A := le_of_lt hA_pos
  have hroot_nonneg : 0 ≤ root := by
    dsimp [root]
    positivity
  have hone_le_root : 1 ≤ root := by
    dsimp [root]
    exact Real.one_le_rpow hA (by positivity)
  have hroot_pos : 0 < root := lt_of_lt_of_le zero_lt_one hone_le_root
  have hK_ge_root : root ≤ (K : ℝ) := by
    dsimp [K]
    exact Nat.le_ceil root
  have hK_ge_one_nat : 1 ≤ K := by
    exact_mod_cast (le_trans hone_le_root hK_ge_root)
  have hK_pos : 0 < (K : ℝ) := by
    exact_mod_cast hK_ge_one_nat
  have hK_nonneg : 0 ≤ (K : ℝ) := le_of_lt hK_pos
  have hK_le_two_root : (K : ℝ) ≤ 2 * root := by
    have hceil_lt : (K : ℝ) < root + 1 := by
      dsimp [K]
      exact Nat.ceil_lt_add_one hroot_nonneg
    have hroot_add_le : root + 1 ≤ 2 * root := by
      nlinarith [hone_le_root]
    exact le_trans (le_of_lt hceil_lt) hroot_add_le
  have hroot_pow_div : root ^ (eta + 1) / A = 1 / A ^ p := by
    have hroot_pow : root ^ (eta + 1) = A ^ ((eta + 1) / beta) := by
      dsimp [root]
      rw [← Real.rpow_mul hA_nonneg]
      congr 1
      field_simp [hbeta_ne]
    calc
      root ^ (eta + 1) / A = A ^ ((eta + 1) / beta) / A ^ (1 : ℝ) := by
        rw [hroot_pow, Real.rpow_one]
      _ = A ^ (((eta + 1) / beta) - 1) := by
        rw [← Real.rpow_sub hA_pos]
      _ = A ^ (-p) := by
        congr 1
        dsimp [p, d, beta]
        have htau_ne : 1 + tau ≠ 0 := by linarith
        field_simp [htau_ne]
        ring
      _ = 1 / A ^ p := by
        rw [Real.rpow_neg hA_nonneg, inv_eq_one_div]
  have hroot_neg_pow : root ^ (-d) = 1 / A ^ p := by
    calc
      root ^ (-d) = A ^ ((1 / beta) * (-d)) := by
        dsimp [root]
        rw [← Real.rpow_mul hA_nonneg]
      _ = A ^ (-p) := by
        congr 1
        dsimp [p]
        ring
      _ = 1 / A ^ p := by
        rw [Real.rpow_neg hA_nonneg, inv_eq_one_div]
  have hsmall_point :
      ∀ k ∈ s.filter (fun k : ℕ => k + 1 ≤ K),
        y k / x k ≤ (K : ℝ) ^ eta / A := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hks, hkK⟩
    have hkIcc : k ∈ Finset.Icc Q R := by
      simpa [s] using hks
    have hQk : Q ≤ k := (Finset.mem_Icc.mp hkIcc).1
    have hkR : k ≤ R := (Finset.mem_Icc.mp hkIcc).2
    have hA_le_x : A ≤ x k := le_trans (le_max_left A (((k + 1 : ℕ) : ℝ) ^ (1 + tau))) (hx k hQk hkR)
    have hx_pos : 0 < x k := lt_of_lt_of_le hA_pos hA_le_x
    have hy_div_x_le : y k / x k ≤ y k / A :=
      div_le_div_of_nonneg_left (hy_nonneg k) hA_pos hA_le_x
    have hy_div_A_le : y k / A ≤ (((k + 1 : ℕ) : ℝ) ^ eta) / A :=
      div_le_div_of_nonneg_right (hy_bound k) hA_nonneg
    have hk_cast_le : (((k + 1 : ℕ) : ℝ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast hkK
    have hpow_le : (((k + 1 : ℕ) : ℝ) ^ eta) ≤ (K : ℝ) ^ eta := by
      exact Real.rpow_le_rpow (by positivity) hk_cast_le heta_nonneg
    have hpow_div_le : (((k + 1 : ℕ) : ℝ) ^ eta) / A ≤ (K : ℝ) ^ eta / A :=
      div_le_div_of_nonneg_right hpow_le hA_nonneg
    exact le_trans hy_div_x_le (le_trans hy_div_A_le hpow_div_le)
  have hsmall_card_nat : (s.filter (fun k : ℕ => k + 1 ≤ K)).card ≤ K := by
    simpa using
      (Finset.card_le_card (s := s.filter (fun k : ℕ => k + 1 ≤ K)) (t := Finset.range K) (by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨_, hkK⟩
        exact Finset.mem_range.mpr (Nat.lt_of_succ_le hkK)))
  have hsmall_card : ((s.filter (fun k : ℕ => k + 1 ≤ K)).card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast hsmall_card_nat
  have hsmall_sum :
      (∑ k ∈ s.filter (fun k : ℕ => k + 1 ≤ K), y k / x k) ≤
        2 ^ (eta + 1) / A ^ p := by
    have hbound_nonneg : 0 ≤ (K : ℝ) ^ eta / A := by
      positivity
    calc
      (∑ k ∈ s.filter (fun k : ℕ => k + 1 ≤ K), y k / x k)
          ≤ ((s.filter (fun k : ℕ => k + 1 ≤ K)).card : ℝ) * ((K : ℝ) ^ eta / A) := by
            simpa [nsmul_eq_mul] using
              (Finset.sum_le_card_nsmul (s.filter (fun k : ℕ => k + 1 ≤ K))
                (fun k => y k / x k) ((K : ℝ) ^ eta / A) hsmall_point)
      _ ≤ (K : ℝ) * ((K : ℝ) ^ eta / A) := by
            exact mul_le_mul_of_nonneg_right hsmall_card hbound_nonneg
      _ ≤ (2 * root) * ((2 * root) ^ eta / A) := by
            have hpow_le : (K : ℝ) ^ eta ≤ (2 * root) ^ eta := by
              exact Real.rpow_le_rpow hK_nonneg hK_le_two_root heta_nonneg
            gcongr
      _ = 2 ^ (eta + 1) * (root ^ (eta + 1) / A) := by
            have hbase_pos : 0 < 2 * root := by positivity
            calc
              (2 * root) * ((2 * root) ^ eta / A)
                  = ((2 * root) * (2 * root) ^ eta) / A := by ring
              _ = (2 * root) ^ (eta + 1) / A := by
                    have hne : (1 : ℝ) + eta ≠ 0 := by linarith
                    have hmul_pow : (2 * root) * (2 * root) ^ eta = (2 * root) ^ (eta + 1) := by
                      calc
                        (2 * root) * (2 * root) ^ eta = (2 * root) ^ (1 : ℝ) * (2 * root) ^ eta := by
                          rw [Real.rpow_one]
                        _ = (2 * root) ^ ((1 : ℝ) + eta) := by
                          rw [← Real.rpow_add' (le_of_lt hbase_pos) hne]
                        _ = (2 * root) ^ (eta + 1) := by
                          ring_nf
                    rw [hmul_pow]
              _ = (2 ^ (eta + 1) * root ^ (eta + 1)) / A := by
                    rw [Real.mul_rpow (by positivity) hroot_nonneg]
              _ = 2 ^ (eta + 1) * (root ^ (eta + 1) / A) := by ring
      _ = 2 ^ (eta + 1) / A ^ p := by
            rw [hroot_pow_div]
            ring
  have htail_point :
      ∀ k ∈ s.filter (fun k : ℕ => ¬ k + 1 ≤ K),
        y k / x k ≤ (((k + 1 : ℕ) : ℝ) ^ (-(1 + d))) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hks, _⟩
    have hkIcc : k ∈ Finset.Icc Q R := by
      simpa [s] using hks
    have hQk : Q ≤ k := (Finset.mem_Icc.mp hkIcc).1
    have hkR : k ≤ R := (Finset.mem_Icc.mp hkIcc).2
    have hpoly_le_x : (((k + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ x k :=
      le_trans (le_max_right A (((k + 1 : ℕ) : ℝ) ^ (1 + tau))) (hx k hQk hkR)
    have hn_pos : 0 < (((k + 1 : ℕ) : ℝ) : ℝ) := by positivity
    have hden_pos : 0 < (((k + 1 : ℕ) : ℝ) ^ (1 + tau)) := Real.rpow_pos_of_pos hn_pos _
    have hy_div_x_le : y k / x k ≤ y k / (((k + 1 : ℕ) : ℝ) ^ (1 + tau)) :=
      div_le_div_of_nonneg_left (hy_nonneg k) hden_pos hpoly_le_x
    have hy_div_poly_le :
        y k / (((k + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤
          (((k + 1 : ℕ) : ℝ) ^ eta) / (((k + 1 : ℕ) : ℝ) ^ (1 + tau)) :=
      div_le_div_of_nonneg_right (hy_bound k) (le_of_lt hden_pos)
    have hpow_eq :
        (((k + 1 : ℕ) : ℝ) ^ eta) / (((k + 1 : ℕ) : ℝ) ^ (1 + tau)) =
          (((k + 1 : ℕ) : ℝ) ^ (-(1 + d))) := by
      calc
        (((k + 1 : ℕ) : ℝ) ^ eta) / (((k + 1 : ℕ) : ℝ) ^ (1 + tau))
            = (((k + 1 : ℕ) : ℝ) ^ (eta - (1 + tau))) := by
              rw [Real.rpow_sub hn_pos]
        _ = (((k + 1 : ℕ) : ℝ) ^ (-(1 + d))) := by
              congr 1
              dsimp [d]
              ring
    exact le_trans hy_div_x_le (le_trans hy_div_poly_le (le_of_eq hpow_eq))
  have htail_sum :
      (∑ k ∈ s.filter (fun k : ℕ => ¬ k + 1 ≤ K), y k / x k) ≤
        (1 / d) / A ^ p := by
    have htail_to_Ico :
        (∑ k ∈ s.filter (fun k : ℕ => ¬ k + 1 ≤ K), y k / x k) ≤
          ∑ k ∈ Finset.Ico K (R + 1), (((k + 1 : ℕ) : ℝ) ^ (-(1 + d))) := by
      calc
        (∑ k ∈ s.filter (fun k : ℕ => ¬ k + 1 ≤ K), y k / x k)
            ≤ ∑ k ∈ s.filter (fun k : ℕ => ¬ k + 1 ≤ K), (((k + 1 : ℕ) : ℝ) ^ (-(1 + d))) := by
              exact Finset.sum_le_sum htail_point
        _ ≤ ∑ k ∈ Finset.Ico K (R + 1), (((k + 1 : ℕ) : ℝ) ^ (-(1 + d))) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
              · intro k hk
                rcases Finset.mem_filter.mp hk with ⟨hks, hkK⟩
                have hkIcc : k ∈ Finset.Icc Q R := by
                  simpa [s] using hks
                have hkR : k ≤ R := (Finset.mem_Icc.mp hkIcc).2
                have hKk : K ≤ k := Nat.le_of_not_lt (by
                  intro hklt
                  exact hkK (Nat.succ_le_of_lt hklt))
                exact Finset.mem_Ico.mpr ⟨hKk, Nat.lt_succ_of_le hkR⟩
              · intro k _ _
                positivity
    by_cases hKR : K ≤ R + 1
    · have hantitone : AntitoneOn (fun t : ℝ => t ^ (-(1 + d))) (Set.Icc (K : ℝ) ((R + 1 : ℕ) : ℝ)) := by
        refine (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith [hd_pos])).mono ?_
        intro z hz
        exact lt_of_lt_of_le hK_pos hz.1
      have hsum_int :
          (∑ k ∈ Finset.Ico K (R + 1), (((k + 1 : ℕ) : ℝ) ^ (-(1 + d)))) ≤
            ∫ t in (K : ℝ)..((R + 1 : ℕ) : ℝ), t ^ (-(1 + d)) := by
        exact AntitoneOn.sum_le_integral_Ico hKR hantitone
      have hzero_not : (0 : ℝ) ∉ Set.uIcc (K : ℝ) ((R + 1 : ℕ) : ℝ) := by
        rw [Set.mem_uIcc]
        rintro (hz | hz)
        · linarith [hK_pos, hz.1]
        · have hKR_real : (K : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by exact_mod_cast hKR
          linarith [hK_pos, hKR_real, hz.1]
      have hintegral_eq :
          (∫ t in (K : ℝ)..((R + 1 : ℕ) : ℝ), t ^ (-(1 + d))) =
            (((R + 1 : ℕ) : ℝ) ^ (-d) - (K : ℝ) ^ (-d)) / (-d) := by
        have hcond : -1 < (-(1 + d) : ℝ) ∨ (-(1 + d) : ℝ) ≠ -1 ∧ (0 : ℝ) ∉ Set.uIcc (K : ℝ) ((R + 1 : ℕ) : ℝ) := by
          right
          constructor
          · linarith [hd_pos]
          · exact hzero_not
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
          (integral_rpow (a := (K : ℝ)) (b := ((R + 1 : ℕ) : ℝ)) (r := (-(1 + d) : ℝ)) hcond)
      have hintegral_le :
          (∫ t in (K : ℝ)..((R + 1 : ℕ) : ℝ), t ^ (-(1 + d))) ≤ (K : ℝ) ^ (-d) / d := by
        have hb_nonneg : 0 ≤ (((R + 1 : ℕ) : ℝ) ^ (-d)) := by positivity
        rw [hintegral_eq]
        field_simp [ne_of_gt hd_pos]
        nlinarith
      have hK_neg_le : (K : ℝ) ^ (-d) ≤ root ^ (-d) := by
        exact Real.rpow_le_rpow_of_exponent_nonpos hroot_pos hK_ge_root (by linarith [hd_pos])
      calc
        (∑ k ∈ s.filter (fun k : ℕ => ¬ k + 1 ≤ K), y k / x k)
            ≤ ∫ t in (K : ℝ)..((R + 1 : ℕ) : ℝ), t ^ (-(1 + d)) := le_trans htail_to_Ico hsum_int
        _ ≤ (K : ℝ) ^ (-d) / d := hintegral_le
        _ ≤ root ^ (-d) / d := by
              exact div_le_div_of_nonneg_right hK_neg_le (le_of_lt hd_pos)
        _ = (1 / d) / A ^ p := by
              rw [hroot_neg_pow]
              field_simp [ne_of_gt hd_pos]
    · have hIco_empty : Finset.Ico K (R + 1) = ∅ := by
        exact Finset.Ico_eq_empty_of_le (Nat.le_of_not_ge hKR)
      have htail_nonneg : 0 ≤ (1 / d) / A ^ p := by
        positivity
      calc
        (∑ k ∈ s.filter (fun k : ℕ => ¬ k + 1 ≤ K), y k / x k)
            ≤ ∑ k ∈ Finset.Ico K (R + 1), (((k + 1 : ℕ) : ℝ) ^ (-(1 + d))) := htail_to_Ico
        _ = 0 := by simp [hIco_empty]
        _ ≤ (1 / d) / A ^ p := htail_nonneg
  have hsplit :
      (∑ k ∈ s, y k / x k) =
        (∑ k ∈ s.filter (fun k : ℕ => k + 1 ≤ K), y k / x k) +
          (∑ k ∈ s.filter (fun k : ℕ => ¬ k + 1 ≤ K), y k / x k) := by
    simpa using
      (Finset.sum_filter_add_sum_filter_not (s := s) (p := fun k : ℕ => k + 1 ≤ K)
        (f := fun k : ℕ => y k / x k)).symm
  calc
    (∑ k ∈ Finset.Icc Q R, y k / x k) = ∑ k ∈ s, y k / x k := by rfl
    _ = (∑ k ∈ s.filter (fun k : ℕ => k + 1 ≤ K), y k / x k) +
          (∑ k ∈ s.filter (fun k : ℕ => ¬ k + 1 ≤ K), y k / x k) := hsplit
    _ ≤ 2 ^ (eta + 1) / A ^ p + (1 / d) / A ^ p := add_le_add hsmall_sum htail_sum
    _ = C / A ^ p := by
      dsimp [C]
      ring

@[blueprint "lem:weighted-tail-bound-polynomial"
  (statement := /-- Let $x_k$ and $y_k$ be real sequences, let $\eta$ and $\tau$ be real
    numbers with $0\le \eta<\tau$, and assume that $x_k$ is non-decreasing and
    $0\le y_k\le (k+1)^\eta$ for every $k$. Then there is a constant $C>0$ such that,
    for every pair of natural numbers $Q\le R$, if
    $x_k\ge (k+1)^{1+\tau}$ for all $k\in[Q,R]$, then
    $\sum_{k=Q}^{R}y_k/x_k\le C\,x_Q^{-(\tau-\eta)/(1+\tau)}$. -/)
  (proof := /-- Fix $Q\le R$ and put $A=x_Q$. The lower bound at $k=Q$, together with
    $0\le\eta<\tau$, gives $1\le A$. If $Q\le k\le R$, monotonicity gives
    $A=x_Q\le x_k$, while the local hypothesis gives
    $(k+1)^{1+\tau}\le x_k$. Hence $x_k$ dominates the maximum of these two lower
    bounds on the whole interval. Applying
    \cref{lem:weighted-tail-polynomial-condensation} with this value of $A$ gives
    the required estimate. -/)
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
  obtain ⟨C, hC_pos, hC⟩ :=
    weighted_tail_polynomial_condensation x y eta tau heta_nonneg heta_tau hy_nonneg
      hy_bound
  refine ⟨C, hC_pos, ?_⟩
  intro Q R hQR hx_lower
  have htau_nonneg : 0 ≤ tau := by
    linarith
  have hpow_nonneg : 0 ≤ 1 + tau := by
    linarith
  have hbase_one : (1 : ℝ) ≤ ((Q + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le Q)
  have hxQ_one : 1 ≤ x Q := by
    exact (Real.one_le_rpow hbase_one hpow_nonneg).trans (hx_lower Q le_rfl hQR)
  exact hC (x Q) hxQ_one Q R hQR (fun k hQk hkR =>
    max_le (hx_mono hQk) (hx_lower k hQk hkR))

@[blueprint "lem:weighted-tail-exponential-logarithmic"
  (statement := /-- Let $\eta\ge 0$, and let $x,y:\mathbb{N}\to\mathbb{R}$ satisfy
    $y_k\ge 0$ and $y_k\le (k+1)^\eta$ for every $k\in\mathbb{N}$. Then there
    exists a constant $C>0$ such that, for every real number $A\ge e$ and all natural
    numbers $Q\le R$, if $\max\{A,\exp(k+1)\}\le x_k$ for every
    $k\in\mathbb{N}$ with $Q\le k\le R$, then
    $\sum_{k=Q}^{R}y_k/x_k\le C(\log A)^{1+\eta}/A$. -/)
  (proof := /-- Put $C=4e\max\{1,(2\eta)^\eta\}$. It is enough to bound the extremal
    kernel obtained by replacing $y_k$ with $(k+1)^\eta$ and $x_k$ with
    $\max\{A,\exp(k+1)\}$. Fix $A\ge e$, set $u=(\log A)^{-1}/2$, and put
    $r=e^{-u}$. Since $\log A\ge 1$, one has $0<u\le 1/2$, and the finite geometric
    sum over any interval satisfies $\sum r^k\le 4\log A$; this follows from the
    finite geometric-sum formula and the bound $1-e^{-u}\ge u/2$. For
    $n=k+1$, the inequalities $A\le\max\{A,e^n\}$ and
    $e^n\le\max\{A,e^n\}$ imply, after raising them to the powers
    $1-2u$ and $2u$, that $(A/e)e^{2un}\le\max\{A,e^n\}$. The standard
    power-exponential bound gives
    $n^\eta\le ((2\eta)\log A)^\eta e^{un}\le
    \max\{1,(2\eta)^\eta\}(\log A)^\eta e^{un}$. Hence each kernel term is at most
    $(e/A)\max\{1,(2\eta)^\eta\}(\log A)^\eta r^k$. Summing over the interval gives
    the claimed estimate with the chosen $C$. -/)
  (title := /-- Exponential logarithmic tail estimate -/)
  (latexEnv := "lemma")]
lemma weighted_tail_exponential_logarithmic
    (x y : ℕ → ℝ) (eta : ℝ)
    (heta_nonneg : 0 ≤ eta)
    (hy_nonneg : ∀ k : ℕ, 0 ≤ y k)
    (hy_bound : ∀ k : ℕ, y k ≤ (((k + 1 : ℕ) : ℝ) ^ eta)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ A : ℝ, Real.exp 1 ≤ A →
      ∀ Q R : ℕ, Q ≤ R →
        (∀ k : ℕ, Q ≤ k → k ≤ R →
          max A (Real.exp (((k + 1 : ℕ) : ℝ))) ≤ x k) →
        (∑ k ∈ Finset.Icc Q R, y k / x k) ≤
          C * (Real.log A) ^ (1 + eta) / A := by
  classical
  let C : ℝ := 4 * Real.exp 1 * max 1 ((2 * eta) ^ eta)
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro A hA Q R hQR hx
    have hApos : 0 < A := lt_of_lt_of_le (Real.exp_pos 1) hA
    have hlog_ge_one : 1 ≤ Real.log A := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hA
    have hlog_pos : 0 < Real.log A := lt_of_lt_of_le zero_lt_one hlog_ge_one
    have hkernel :
        (∑ k ∈ Finset.Icc Q R,
            (((k + 1 : ℕ) : ℝ) ^ eta) /
              max A (Real.exp (((k + 1 : ℕ) : ℝ)))) ≤
          C * (Real.log A) ^ (1 + eta) / A := by
      let u : ℝ := (Real.log A)⁻¹ / 2
      let r : ℝ := Real.exp (-u)
      have hu_pos : 0 < u := by
        dsimp [u]
        positivity
      have htwo_u : 2 * u = (Real.log A)⁻¹ := by
        dsimp [u]
        ring
      have hr_nonneg : 0 ≤ r := by
        dsimp [r]
        positivity
      have hr_lt_one : r < 1 := by
        dsimp [r]
        rw [Real.exp_lt_one_iff]
        linarith [hu_pos]
      have hgeom : (∑ k ∈ Finset.Icc Q R, r ^ k) ≤ 4 * Real.log A := by
        have hden_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
        have hsum_le_inv : (∑ k ∈ Finset.Icc Q R, r ^ k) ≤ (1 - r)⁻¹ := by
          rw [← Finset.Ico_succ_right_eq_Icc Q R]
          calc
            (∑ k ∈ Finset.Ico Q (Order.succ R), r ^ k) ≤ r ^ Q / (1 - r) := by
              exact geom_sum_Ico_le_of_lt_one hr_nonneg hr_lt_one
            _ ≤ 1 / (1 - r) := by
              exact div_le_div_of_nonneg_right (pow_le_one₀ hr_nonneg hr_lt_one.le) hden_pos.le
            _ = (1 - r)⁻¹ := by ring
        have hu_le_half : u ≤ 1 / 2 := by
          dsimp [u]
          have hinv_le_one : (Real.log A)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlog_ge_one
          linarith
        have hr_le_inv : r ≤ (1 + u)⁻¹ := by
          dsimp [r]
          rw [Real.exp_neg]
          exact (inv_le_inv₀ (Real.exp_pos u) (by positivity : 0 < 1 + u)).2
            (by simpa [add_comm] using Real.add_one_le_exp u)
        have hhalf_le : u / 2 ≤ 1 - r := by
          have hfrac : u / 2 ≤ 1 - (1 + u)⁻¹ := by
            have h1u_pos : 0 < 1 + u := by positivity
            field_simp [h1u_pos.ne']
            nlinarith [hu_pos.le, hu_le_half]
          linarith
        have hhalf_pos : 0 < u / 2 := by positivity
        have hinv_bound : (1 - r)⁻¹ ≤ (u / 2)⁻¹ :=
          (inv_le_inv₀ hden_pos hhalf_pos).2 hhalf_le
        have hhalf_inv : (u / 2)⁻¹ = 4 * Real.log A := by
          dsimp [u]
          field_simp [hlog_pos.ne']
          ring
        exact hsum_le_inv.trans (hinv_bound.trans_eq hhalf_inv)
      have htwou_pos : 0 < 2 * u := by positivity
      have htwou_le_one : 2 * u ≤ 1 := by
        rw [htwo_u]
        exact inv_le_one_of_one_le₀ hlog_ge_one
      have hone_sub_twou_nonneg : 0 ≤ 1 - 2 * u := sub_nonneg.mpr htwou_le_one
      have hmax_lower : ∀ n : ℝ, 0 ≤ n →
          A / Real.exp 1 * Real.exp ((2 * u) * n) ≤ max A (Real.exp n) := by
        intro n hn_nonneg
        let M : ℝ := max A (Real.exp n)
        have hMpos : 0 < M := lt_of_lt_of_le hApos (le_max_left A (Real.exp n))
        have hA_rpow : A ^ (1 - 2 * u) = A / Real.exp 1 := by
          rw [htwo_u]
          rw [Real.rpow_def_of_pos hApos]
          have hmul : Real.log A * (1 - (Real.log A)⁻¹) = Real.log A - 1 := by
            field_simp [hlog_pos.ne']
          rw [hmul, Real.exp_sub, Real.exp_log hApos]
        have hE_rpow : (Real.exp n) ^ (2 * u) = Real.exp ((2 * u) * n) := by
          rw [← Real.exp_mul n (2 * u)]
          ring_nf
        have hgeom_le : A ^ (1 - 2 * u) * (Real.exp n) ^ (2 * u) ≤ M := by
          have hpowA : A ^ (1 - 2 * u) ≤ M ^ (1 - 2 * u) := by
            exact Real.rpow_le_rpow hApos.le (le_max_left A (Real.exp n)) hone_sub_twou_nonneg
          have hpowE : (Real.exp n) ^ (2 * u) ≤ M ^ (2 * u) := by
            exact Real.rpow_le_rpow (Real.exp_pos n).le (le_max_right A (Real.exp n)) htwou_pos.le
          calc
            A ^ (1 - 2 * u) * (Real.exp n) ^ (2 * u) ≤
                M ^ (1 - 2 * u) * M ^ (2 * u) := by
              exact mul_le_mul hpowA hpowE
                (Real.rpow_nonneg (Real.exp_pos n).le (2 * u))
                (Real.rpow_nonneg hMpos.le (1 - 2 * u))
            _ = M ^ ((1 - 2 * u) + (2 * u)) := by
              rw [Real.rpow_add hMpos]
            _ = M := by
              ring_nf
              rw [Real.rpow_one]
        calc
          A / Real.exp 1 * Real.exp ((2 * u) * n) =
              A ^ (1 - 2 * u) * (Real.exp n) ^ (2 * u) := by
            rw [hA_rpow, hE_rpow]
          _ ≤ M := hgeom_le
      have hterm : ∀ k ∈ Finset.Icc Q R,
          (((k + 1 : ℕ) : ℝ) ^ eta) /
              max A (Real.exp (((k + 1 : ℕ) : ℝ))) ≤
            (Real.exp 1 / A) * max 1 ((2 * eta) ^ eta) *
              (Real.log A) ^ eta * r ^ k := by
        intro k hk
        let n : ℝ := ((k + 1 : ℕ) : ℝ)
        have hn_pos : 0 < n := by
          dsimp [n]
          positivity
        have hn_nonneg : 0 ≤ n := hn_pos.le
        let D : ℝ := A / Real.exp 1 * Real.exp ((2 * u) * n)
        have hD_pos : 0 < D := by
          dsimp [D]
          positivity
        have hD_le : D ≤ max A (Real.exp n) := hmax_lower n hn_nonneg
        have hpow_raw : n ^ eta ≤ ((2 * eta) * Real.log A) ^ eta * Real.exp (u * n) := by
          have hraw := ProbabilityTheory.rpow_abs_le_mul_exp_abs n heta_nonneg (ne_of_gt hu_pos)
          have hn_abs : |n| = n := abs_of_nonneg hn_nonneg
          have hu_abs : |u| = u := abs_of_pos hu_pos
          have hdivu : eta / u = (2 * eta) * Real.log A := by
            dsimp [u]
            field_simp [hlog_pos.ne']
          simpa [hn_abs, hu_abs, hdivu, mul_comm, mul_left_comm, mul_assoc] using hraw
        have hpow_factor : ((2 * eta) * Real.log A) ^ eta ≤
            max 1 ((2 * eta) ^ eta) * (Real.log A) ^ eta := by
          have htweta_nonneg : 0 ≤ 2 * eta := by nlinarith [heta_nonneg]
          rw [Real.mul_rpow htweta_nonneg hlog_pos.le]
          exact mul_le_mul_of_nonneg_right (le_max_right 1 ((2 * eta) ^ eta))
            (Real.rpow_nonneg hlog_pos.le eta)
        have hpow_bound : n ^ eta ≤
            max 1 ((2 * eta) ^ eta) * (Real.log A) ^ eta * Real.exp (u * n) := by
          exact hpow_raw.trans (mul_le_mul_of_nonneg_right hpow_factor (Real.exp_pos (u * n)).le)
        have hdiv_bound : n ^ eta / max A (Real.exp n) ≤
            (Real.exp 1 / A) * max 1 ((2 * eta) ^ eta) *
              (Real.log A) ^ eta * Real.exp (-u * n) := by
          calc
            n ^ eta / max A (Real.exp n) ≤ n ^ eta / D := by
              exact div_le_div_of_nonneg_left (Real.rpow_nonneg hn_nonneg eta) hD_pos hD_le
            _ ≤ (max 1 ((2 * eta) ^ eta) * (Real.log A) ^ eta * Real.exp (u * n)) / D := by
              exact div_le_div_of_nonneg_right hpow_bound hD_pos.le
            _ = (Real.exp 1 / A) * max 1 ((2 * eta) ^ eta) *
                (Real.log A) ^ eta * Real.exp (-u * n) := by
              dsimp [D]
              have hexp_two : Real.exp ((2 * u) * n) = Real.exp (u * n) * Real.exp (u * n) := by
                rw [← Real.exp_add]
                congr 1
                ring
              have hneg : -u * n = -(u * n) := by ring
              rw [hexp_two, hneg, Real.exp_neg]
              field_simp [hApos.ne', Real.exp_ne_zero]
        have hexp_le_pow : Real.exp (-u * n) ≤ r ^ k := by
          have hexp_eq : Real.exp (-u * n) = r ^ (k + 1) := by
            dsimp [r, n]
            rw [← Real.exp_nat_mul (-u) (k + 1)]
            congr 1
            ring
          rw [hexp_eq]
          rw [pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg hr_nonneg k) hr_lt_one.le
        have hcoef_nonneg : 0 ≤ (Real.exp 1 / A) * max 1 ((2 * eta) ^ eta) *
            (Real.log A) ^ eta := by
          positivity
        calc
          (((k + 1 : ℕ) : ℝ) ^ eta) /
              max A (Real.exp (((k + 1 : ℕ) : ℝ))) = n ^ eta / max A (Real.exp n) := by
            dsimp [n]
          _ ≤ (Real.exp 1 / A) * max 1 ((2 * eta) ^ eta) *
              (Real.log A) ^ eta * Real.exp (-u * n) := hdiv_bound
          _ ≤ (Real.exp 1 / A) * max 1 ((2 * eta) ^ eta) *
              (Real.log A) ^ eta * r ^ k := by
            exact mul_le_mul_of_nonneg_left hexp_le_pow hcoef_nonneg
      calc
        (∑ k ∈ Finset.Icc Q R,
            (((k + 1 : ℕ) : ℝ) ^ eta) /
              max A (Real.exp (((k + 1 : ℕ) : ℝ)))) ≤
            ∑ k ∈ Finset.Icc Q R,
              (Real.exp 1 / A) * max 1 ((2 * eta) ^ eta) *
                (Real.log A) ^ eta * r ^ k := by
          exact Finset.sum_le_sum hterm
        _ = ((Real.exp 1 / A) * max 1 ((2 * eta) ^ eta) *
              (Real.log A) ^ eta) * (∑ k ∈ Finset.Icc Q R, r ^ k) := by
          simp [Finset.mul_sum, mul_assoc]
        _ ≤ ((Real.exp 1 / A) * max 1 ((2 * eta) ^ eta) *
              (Real.log A) ^ eta) * (4 * Real.log A) := by
          gcongr
        _ = C * (Real.log A) ^ (1 + eta) / A := by
          dsimp [C]
          rw [show (Real.log A) ^ (1 + eta) = Real.log A * (Real.log A) ^ eta by
            rw [show 1 + eta = 1 + eta by rfl, Real.rpow_add hlog_pos 1 eta, Real.rpow_one]]
          ring
    calc
      (∑ k ∈ Finset.Icc Q R, y k / x k) ≤
          ∑ k ∈ Finset.Icc Q R,
            (((k + 1 : ℕ) : ℝ) ^ eta) /
              max A (Real.exp (((k + 1 : ℕ) : ℝ)) ) := by
        refine Finset.sum_le_sum ?_
        intro k hk
        have hkQ : Q ≤ k := (Finset.mem_Icc.mp hk).1
        have hkR : k ≤ R := (Finset.mem_Icc.mp hk).2
        have hDpos : 0 < max A (Real.exp (((k + 1 : ℕ) : ℝ))) := by
          exact lt_of_lt_of_le hApos (le_max_left A (Real.exp (((k + 1 : ℕ) : ℝ))))
        exact (div_le_div_of_nonneg_left (hy_nonneg k) hDpos (hx k hkQ hkR)).trans
          (div_le_div_of_nonneg_right (hy_bound k) hDpos.le)
      _ ≤ C * (Real.log A) ^ (1 + eta) / A := hkernel

@[blueprint "lem:weighted-tail-bound-exponential"
  (statement := /-- Let $\eta\ge 0$ and let $x,y:\mathbb{N}\to\mathbb{R}$.
    Assume that $x$ is non-decreasing, that $y_k\ge 0$ for every $k$, and that
    $y_k\le (k+1)^\eta$ for every $k$. Then there exists a constant $C>0$
    such that, for every pair of natural numbers $Q\le R$, if
    $x_k\ge \exp(k+1)$ for every $k\in[Q,R]$, then
    $\sum_{k=Q}^{R}y_k/x_k\le C(\log x_Q)^{1+\eta}/x_Q$. -/)
  (proof := /-- Fix $Q\le R$ and put $A=x_Q$. The lower bound at $k=Q$ gives
    $\exp(Q+1)\le A$, hence $e\le A$. If $Q\le k\le R$, monotonicity gives
    $A=x_Q\le x_k$, and the local hypothesis gives $\exp(k+1)\le x_k$. Thus the
    hypotheses of \cref{lem:weighted-tail-exponential-logarithmic} hold on the interval,
    and that lemma gives the asserted logarithmic estimate. -/)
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
  obtain ⟨C, hCpos, hC⟩ :=
    weighted_tail_exponential_logarithmic x y eta heta_nonneg hy_nonneg hy_bound
  refine ⟨C, hCpos, ?_⟩
  intro Q R hQR hx_exp
  have hxQ_exp : Real.exp (((Q + 1 : ℕ) : ℝ)) ≤ x Q := hx_exp Q le_rfl hQR
  have hQ_one : (1 : ℝ) ≤ ((Q + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le Q)
  have hA : Real.exp 1 ≤ x Q := by
    exact (Real.exp_le_exp.mpr hQ_one).trans hxQ_exp
  exact hC (x Q) hA Q R hQR fun k hkQ hkR =>
    max_le (hx_mono hkQ) (hx_exp k hkQ hkR)

@[blueprint "lem:weighted-series-converges"
  (statement := /-- Let $d,W$ be natural numbers, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    and let $a,b:\mathbb N\to\mathbb N$ be positive integer sequences, with $0<d$.
    Suppose that there exist real numbers $\eta$ and $\tau$ with $0<\eta<\tau$ such
    that, for every $n\in\mathbb N$, one has
    $b_n\le (n+1)^\eta$ and
    $(n+1)^{1+\tau}\le \prod_{j:\operatorname{Fin}(d)} a_{n+j}^{w_j}$. Then the
    real series
    $\sum_{n=0}^\infty b_n/\prod_{j:\operatorname{Fin}(d)} a_{n+j}^{w_j}$ is
    summable. -/)
  (proof := /-- Since $0<\eta<\tau$, the exponent $1+\tau$ is non-negative, and the
    polynomial lower bound implies that every weighted denominator window is at least $1$.
    Thus all summands are non-negative. Apply
    \cref{lem:weighted-tail-polynomial-condensation} to the real sequences
    $x_n=\prod_{j:\operatorname{Fin}(d)} a_{n+j}^{w_j}$ and $y_n=b_n$, with $A=1$. The
    assumed polynomial lower bound supplies the $(n+1)^{1+\tau}$ part of the maximum
    condition, and the lower bound $1\le x_n$ supplies the other part. Hence every finite
    partial sum over $\{0,\ldots,N-1\}$ is bounded by the same constant. Since the summands
    are non-negative, the bounded-partial-sums criterion for non-negative real series gives
    the desired summability. -/)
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
  rcases hpoly with ⟨eta, tau, heta_pos, heta_tau, hb_bound, hwindow_lower⟩
  have heta_nonneg : 0 ≤ eta := le_of_lt heta_pos
  have htau_nonneg : 0 ≤ tau := by
    linarith
  have hpow_exp_nonneg : 0 ≤ 1 + tau := by
    linarith
  have hwindow_one : ∀ n : ℕ, 1 ≤ weighted_window d w a n := by
    intro n
    have hbase_one : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    exact (Real.one_le_rpow hbase_one hpow_exp_nonneg).trans (hwindow_lower n)
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ (b n : ℝ) / weighted_window d w a n := by
    intro n
    exact div_nonneg (by exact_mod_cast Nat.zero_le (b n))
      (le_trans (show (0 : ℝ) ≤ 1 by norm_num) (hwindow_one n))
  obtain ⟨C, hC_pos, hC⟩ :=
    weighted_tail_polynomial_condensation
      (fun n : ℕ => weighted_window d w a n) (fun n : ℕ => (b n : ℝ)) eta tau
      heta_nonneg heta_tau
      (fun n : ℕ => by positivity) hb_bound
  let fNN : ℕ → NNReal :=
    fun n : ℕ => ⟨(b n : ℝ) / weighted_window d w a n, hterm_nonneg n⟩
  have hpartial : ∀ N : ℕ, ∑ n ∈ Finset.range N, fNN n ≤ ⟨C, le_of_lt hC_pos⟩ := by
    intro N
    rw [← NNReal.coe_le_coe]
    rw [NNReal.coe_sum]
    change (∑ n ∈ Finset.range N, (fNN n : ℝ)) ≤ C
    simp only [fNN, NNReal.coe_mk]
    have hrange_le_icc :
        (∑ n ∈ Finset.range N, (b n : ℝ) / weighted_window d w a n) ≤
          ∑ n ∈ Finset.Icc 0 N, (b n : ℝ) / weighted_window d w a n := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro n hn
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le n, Nat.le_of_lt (Finset.mem_range.mp hn)⟩
      · intro n _ _
        exact hterm_nonneg n
    have hIcc_bound :
        (∑ n ∈ Finset.Icc 0 N, (b n : ℝ) / weighted_window d w a n) ≤ C := by
      have hmax_lower :
          ∀ k : ℕ, 0 ≤ k → k ≤ N →
            max (1 : ℝ) ((((k + 1 : ℕ) : ℝ) ^ (1 + tau))) ≤
              weighted_window d w a k := by
        intro k _ _
        exact max_le (hwindow_one k) (hwindow_lower k)
      have hbound := hC 1 (by norm_num) 0 N (Nat.zero_le N) hmax_lower
      simpa using hbound
    exact hrange_le_icc.trans hIcc_bound
  have hsNN : Summable fNN := NNReal.summable_of_sum_range_le hpartial
  have hsNN' : Summable (fun n : ℕ =>
      (⟨(b n : ℝ) / weighted_window d w a n, hterm_nonneg n⟩ : NNReal)) := by
    simpa [fNN] using hsNN
  exact (NNReal.summable_mk hterm_nonneg).mp hsNN'

@[blueprint "lem:weighted-partial-sums-integral"
  (statement := /-- Let $d>0$, let $w: \operatorname{Fin}(d)\to\mathbb N$ have maximum
    weight $W$, and let $a,b:\mathbb N\to\mathbb N$ with $a_n>0$ for every $n$. For every
    $N\in\mathbb N$, there is an integer $m$ such that, as an equality in $\mathbb Q$,
    \[
      \left(\prod_{k=0}^{N+d-1} a_k^W\right)
      \sum_{n=0}^{N}\frac{b_n}{\prod_{j=0}^{d-1}a_{n+j}^{w_j}}=m.
    \] -/)
  (proof := /-- Unfold \cref{def:denominator-product} and
    \cref{def:weighted-window-rat}. Fix $N$ and a summand index $n\le N$. For each
    $j:\operatorname{Fin}(d)$, the factor $a_{n+j}^{w_j}$ has index $n+j\le N+d-1$.
    By \cref{def:is-weight-maximum}, one has $w_j\le W$, so $a_{n+j}^{w_j}$ divides
    $a_{n+j}^{W}$, and the product of these factors divides
    $D_{N,d}=\prod_{k=0}^{N+d-1}a_k^W$. The positivity hypothesis
    \cref{def:positive-nat-seq} makes the corresponding rational denominator nonzero.
    Hence there is a natural number $q_n$ such that multiplying the $n$th summand by
    $D_{N,d}$ gives the integer $b_nq_n$. A finite induction over the range
    $0\le n\le N$ sums these integer values and gives the required integer $m$. -/)
  (title := /-- Denominator divisibility for partial sums -/)
  (latexEnv := "lemma")]
lemma weighted_partial_sums_integral
    {d W : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (ha_pos : positive_nat_seq a) :
    ∀ N : ℕ,
      ∃ m : ℤ,
        (denominator_product W a (N + d - 1) : ℚ) *
            (∑ n ∈ Finset.range (N + 1), (b n : ℚ) / weighted_window_rat d w a n) =
          (m : ℚ) := by
  classical
  intro N
  let D : ℕ := denominator_product W a (N + d - 1)
  let z : ℕ → ℚ := fun n : ℕ => (b n : ℚ) / weighted_window_rat d w a n
  change ∃ m : ℤ, (D : ℚ) * (∑ n ∈ Finset.range (N + 1), z n) = (m : ℚ)
  have hterm :
      ∀ n ∈ Finset.range (N + 1), ∃ m : ℤ, (D : ℚ) * z n = (m : ℚ) := by
    intro n hn
    let windowNat : ℕ := ∏ j : Fin d, a (n + j.val) ^ w j
    have hwindow_eq : weighted_window_rat d w a n = (windowNat : ℚ) := by
      simp [weighted_window_rat, windowNat]
    have hwindow_pos : 0 < windowNat := by
      dsimp [windowNat]
      exact Finset.prod_pos fun j _ => Nat.pow_pos (ha_pos (n + j.val))
    have hwindow_ne_nat : windowNat ≠ 0 := Nat.ne_of_gt hwindow_pos
    have hwindow_ne : (windowNat : ℚ) ≠ 0 := by
      exact_mod_cast hwindow_ne_nat
    have hnle : n ≤ N := by
      have hnlt := Finset.mem_range.mp hn
      omega
    have hD_eq : D = ∏ k ∈ Finset.range (N + d), a k ^ W := by
      dsimp [D, denominator_product]
      have h : N + d - 1 + 1 = N + d := by
        omega
      rw [h]
    let imageSet : Finset ℕ := (Finset.univ : Finset (Fin d)).image fun j : Fin d => n + j.val
    have hsubset : imageSet ⊆ Finset.range (N + d) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
      exact Finset.mem_range.mpr (by omega)
    have hinj :
        Set.InjOn (fun j : Fin d => n + j.val) (Finset.univ : Finset (Fin d)) := by
      intro j _ k _ hjk
      exact Fin.ext (Nat.add_left_cancel hjk)
    have hprod_image :
        (∏ k ∈ imageSet, a k ^ W) = ∏ j : Fin d, a (n + j.val) ^ W := by
      dsimp [imageSet]
      simpa using
        (Finset.prod_image (s := (Finset.univ : Finset (Fin d)))
          (g := fun j : Fin d => n + j.val) (f := fun k : ℕ => a k ^ W) hinj)
    have hwindowW_dvd_D : (∏ j : Fin d, a (n + j.val) ^ W) ∣ D := by
      have himage_dvd :
          (∏ k ∈ imageSet, a k ^ W) ∣ ∏ k ∈ Finset.range (N + d), a k ^ W :=
        Finset.prod_dvd_prod_of_subset imageSet (Finset.range (N + d))
          (fun k : ℕ => a k ^ W) hsubset
      rw [hD_eq]
      simpa [hprod_image] using himage_dvd
    have hwin_dvd_windowW : windowNat ∣ ∏ j : Fin d, a (n + j.val) ^ W := by
      dsimp [windowNat]
      exact Finset.prod_dvd_prod_of_dvd (s := (Finset.univ : Finset (Fin d)))
        (f := fun j : Fin d => a (n + j.val) ^ w j)
        (g := fun j : Fin d => a (n + j.val) ^ W)
        (fun j _ => Nat.pow_dvd_pow (a (n + j.val)) (hW.1 j))
    have hwin_dvd_D : windowNat ∣ D := hwin_dvd_windowW.trans hwindowW_dvd_D
    rcases hwin_dvd_D with ⟨q, hq⟩
    refine ⟨(b n : ℤ) * (q : ℤ), ?_⟩
    calc
      (D : ℚ) * z n = ((windowNat * q : ℕ) : ℚ) * ((b n : ℚ) / (windowNat : ℚ)) := by
        simp [z, hq, hwindow_eq]
      _ = (b n : ℚ) * (q : ℚ) := by
        rw [Nat.cast_mul]
        field_simp [hwindow_ne]
      _ = (((b n : ℤ) * (q : ℤ) : ℤ) : ℚ) := by
        norm_num
  have hsum_int :
      ∀ s : Finset ℕ, s ⊆ Finset.range (N + 1) →
        ∃ m : ℤ, (∑ n ∈ s, (D : ℚ) * z n) = (m : ℚ) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _
      exact ⟨0, by simp⟩
    · intro n s hns ih hs
      have hs_sub : s ⊆ Finset.range (N + 1) := by
        intro k hk
        exact hs (Finset.mem_insert.mpr (Or.inr hk))
      rcases ih hs_sub with ⟨ms, hms⟩
      have hn_mem : n ∈ Finset.range (N + 1) := hs (Finset.mem_insert_self n s)
      rcases hterm n hn_mem with ⟨mn, hmn⟩
      refine ⟨mn + ms, ?_⟩
      rw [Finset.sum_insert hns]
      rw [hmn, hms]
      simp
  rcases hsum_int (Finset.range (N + 1)) (fun _ h => h) with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rw [Finset.mul_sum]
  exact hm

@[blueprint "lem:weighted-local-peak-root-sum"
  (statement := /-- If $c$ is the unique positive root of the weighted characteristic
    polynomial $P_w$, then evaluating $P_w$ at $c$ gives
    $(c-1)\sum_j w_jc^j-Wc^{d-1}=0$. -/)
  (proof := /-- This is the defining root equation from
    \cref{def:unique-positive-root} after expanding \cref{def:weight-polynomial} and
    evaluating the finite polynomial sum term by term. -/)
  (title := /-- Evaluated weighted root equation -/)
  (latexEnv := "lemma")]
lemma weighted_local_peak_root_sum
    {d W : ℕ} {w : Fin d → ℕ} {c : ℝ}
    (hc : unique_positive_root (weight_polynomial d w W) c) :
    (c - 1) * (∑ j : Fin d, (w j : ℝ) * c ^ j.val) -
      (W : ℝ) * c ^ (d - 1) = 0 := by
  have hroot_eval :
      (c - 1) *
          Polynomial.eval c
            (∑ j : Fin d, Polynomial.C (w j : ℝ) * (Polynomial.X : Polynomial ℝ) ^ j.val) -
        (W : ℝ) * c ^ (d - 1) = 0 := by
    simpa [unique_positive_root, weight_polynomial, Polynomial.IsRoot.def] using hc.2.1
  simpa [Polynomial.eval_finset_sum] using hroot_eval

@[blueprint "lem:weighted-local-peak-weight-positive"
  (statement := /-- Under the maximum-weight hypothesis and the unique-positive-root
    hypothesis for $P_w$, the maximum weight $W$ is positive. -/)
  (proof := /-- If $W=0$, then \cref{def:is-weight-maximum} forces every weight to be
    zero, so \cref{def:weight-polynomial} is the zero polynomial. Both $1$ and $2$ are
    then positive roots, contradicting uniqueness in \cref{def:unique-positive-root}. -/)
  (title := /-- Positive maximum weight -/)
  (latexEnv := "lemma")]
lemma weighted_local_peak_weight_positive
    {d W : ℕ} {w : Fin d → ℕ} {c : ℝ}
    (hW : is_weight_maximum d w W)
    (hc : unique_positive_root (weight_polynomial d w W) c) :
    0 < W := by
  by_contra hW_not_pos
  have hW_zero : W = 0 := Nat.eq_zero_of_not_pos hW_not_pos
  have hw_zero : ∀ j : Fin d, w j = 0 := by
    intro j
    exact Nat.eq_zero_of_le_zero (by simpa [hW_zero] using hW.1 j)
  have hroot_one : Polynomial.IsRoot (weight_polynomial d w W) (1 : ℝ) := by
    rw [Polynomial.IsRoot.def]
    simp [weight_polynomial, hW_zero, hw_zero]
  have hroot_two : Polynomial.IsRoot (weight_polynomial d w W) (2 : ℝ) := by
    rw [Polynomial.IsRoot.def]
    simp [weight_polynomial, hW_zero, hw_zero]
  have hone : (1 : ℝ) = c := hc.2.2 1 (by norm_num) hroot_one
  have htwo : (2 : ℝ) = c := hc.2.2 2 (by norm_num) hroot_two
  linarith

@[blueprint "lem:weighted-local-peak-base-gt-one"
  (statement := /-- Under the maximum-weight and unique-positive-root hypotheses for
    $P_w$, the root $c$ is greater than $1$. -/)
  (proof := /-- By \cref{lem:weighted-local-peak-weight-positive}, $W>0$. The evaluated
    root equation from \cref{lem:weighted-local-peak-root-sum} has positive right-hand
    side. The weighted sum is positive because \cref{def:is-weight-maximum} supplies an
    index at which the positive value $W$ is attained. Hence $c-1>0$. -/)
  (title := /-- The weighted root is larger than one -/)
  (latexEnv := "lemma")]
lemma weighted_local_peak_base_gt_one
    {d W : ℕ} {w : Fin d → ℕ} {c : ℝ}
    (hW : is_weight_maximum d w W)
    (hc : unique_positive_root (weight_polynomial d w W) c) :
    1 < c := by
  have hc_pos : 0 < c := hc.1
  have hroot_sum := weighted_local_peak_root_sum (d := d) (W := W) (w := w) (c := c) hc
  have hW_pos := weighted_local_peak_weight_positive (d := d) (W := W) (w := w) (c := c) hW hc
  have hweight_sum_pos : 0 < ∑ j : Fin d, (w j : ℝ) * c ^ j.val := by
    rcases hW.2 with ⟨j, hj⟩
    have hterm_pos : 0 < (w j : ℝ) * c ^ j.val := by
      have hwj_pos : 0 < (w j : ℝ) := by
        exact_mod_cast (by simpa [hj] using hW_pos)
      positivity
    have hle : (w j : ℝ) * c ^ j.val ≤ ∑ j : Fin d, (w j : ℝ) * c ^ j.val := by
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun i : Fin d => (w i : ℝ) * c ^ i.val) (by intro i hi; positivity) (by simp)
    exact lt_of_lt_of_le hterm_pos hle
  have hright_pos : 0 < (W : ℝ) * c ^ (d - 1) := by
    positivity
  have hmul_pos : 0 < (c - 1) * (∑ j : Fin d, (w j : ℝ) * c ^ j.val) := by
    nlinarith [hroot_sum, hright_pos]
  have hmul_pos' : 0 < (∑ j : Fin d, (w j : ℝ) * c ^ j.val) * (c - 1) := by
    simpa [mul_comm] using hmul_pos
  have hc_sub_pos : 0 < c - 1 := pos_of_mul_pos_right hmul_pos' hweight_sum_pos.le
  linarith

@[blueprint "lem:weighted-local-peak-terminal-gt-one"
  (statement := /-- Under the hypotheses of the local peak lemma, the terminal value
    $a_{Q+1}$ is greater than $1$ after casting to $\mathbb R$. -/)
  (proof := /-- By \cref{lem:weighted-local-peak-base-gt-one}, all powers of $c$ in the
    peak inequality are positive. Applying the peak inequality at $k=P$ and using
    $P\le Q$ gives a positive right-hand side, since $\log(a_P)\ge0$ for natural
    numbers. Positivity of the denominators therefore implies
    $\log(a_{Q+1})>0$, and monotonicity of the logarithm gives $a_{Q+1}>1$. -/)
  (title := /-- The terminal denominator is larger than one -/)
  (latexEnv := "lemma")]
lemma weighted_local_peak_terminal_gt_one
    {d W : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ} {c : ℝ} {P Q : ℕ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (hQ : P + d - 1 ≤ Q)
    (hpeak : ∀ k : ℕ, P ≤ k → k ≤ Q →
      Real.log (a k : ℝ) / c ^ k <
        (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
          (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) :
    1 < (a (Q + 1) : ℝ) := by
  have hc_gt_one := weighted_local_peak_base_gt_one (d := d) (W := W) (w := w) (c := c) hW hc
  have hP_le_Q : P ≤ Q := by
    omega
  have hA_log_pos : 0 < Real.log (a (Q + 1) : ℝ) := by
    have hleft_nonneg : 0 ≤ Real.log (a P : ℝ) / c ^ P := by
      exact div_nonneg (Real.log_natCast_nonneg (a P)) (by positivity)
    have hpeakP := hpeak P le_rfl hP_le_Q
    have hright_pos :
        0 < (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
          (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹)) :=
      lt_of_le_of_lt hleft_nonneg hpeakP
    have hden_pos : 0 < 1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) := by
      positivity
    have hquot_pos : 0 < Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1) :=
      (div_pos_iff_of_pos_right hden_pos).mp hright_pos
    exact (div_pos_iff_of_pos_right (by positivity : 0 < c ^ (Q + 1))).mp hquot_pos
  have hA_ne_zero : a (Q + 1) ≠ 0 := by
    intro hzero
    simpa [hzero] using hA_log_pos
  have hA_pos : 0 < (a (Q + 1) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hA_ne_zero
  have hlog_one_lt : Real.log (1 : ℝ) < Real.log (a (Q + 1) : ℝ) := by
    simpa using hA_log_pos
  exact (Real.log_lt_log_iff zero_lt_one hA_pos).mp hlog_one_lt

@[blueprint "def:weighted-local-peak-coeff"
  (statement := /-- The residual coefficient at an index $k$ is $W$ minus the weight of
    the unique shifted denominator-window index landing at $k$, if such an index exists. -/)
  (title := /-- Residual local-peak coefficient -/)
  (latexEnv := "definition")]
noncomputable def weighted_local_peak_coeff
    (d W : ℕ) (w : Fin d → ℕ) (Q : ℕ) (k : ℕ) : ℝ :=
  (W : ℝ) -
    ∑ j : Fin d,
      if Q + 1 - (d - 1) + j.val = k then (w j : ℝ) else 0

@[blueprint "lem:weighted-local-peak-coeff-nonneg"
  (statement := /-- Every residual local-peak coefficient is non-negative when $W$ is
    the maximum weight. -/)
  (proof := /-- At most one shifted denominator-window index can land at a fixed $k$.
    If none does, the subtracted sum is zero. If one does, the sum is exactly the
    corresponding weight, which is at most $W$ by \cref{def:is-weight-maximum}. -/)
  (title := /-- Non-negative residual coefficients -/)
  (latexEnv := "lemma")]
lemma weighted_local_peak_coeff_nonneg
    {d W : ℕ} {w : Fin d → ℕ} {Q k : ℕ}
    (hW : is_weight_maximum d w W) :
    0 ≤ weighted_local_peak_coeff d W w Q k := by
  classical
  unfold weighted_local_peak_coeff
  by_cases hhit : ∃ j : Fin d, Q + 1 - (d - 1) + j.val = k
  · rcases hhit with ⟨j, hj⟩
    have hsum :
        (∑ i : Fin d,
          if Q + 1 - (d - 1) + i.val = k then (w i : ℝ) else 0) = (w j : ℝ) := by
      have hsingle :
          (∑ i : Fin d,
            if Q + 1 - (d - 1) + i.val = k then (w i : ℝ) else 0) =
              (if Q + 1 - (d - 1) + j.val = k then (w j : ℝ) else 0) := by
        refine Finset.sum_eq_single (s := Finset.univ)
          (f := fun i : Fin d => if Q + 1 - (d - 1) + i.val = k then (w i : ℝ) else 0) j ?_ ?_
        · intro i hi hij
          have hneq : Q + 1 - (d - 1) + i.val ≠ k := by
            intro hi_eq
            apply hij
            apply Fin.ext
            omega
          simp [hneq]
        · intro hjnot
          simp at hjnot
      simpa [hj] using hsingle
    have hwj_le : (w j : ℝ) ≤ W := by
      exact_mod_cast hW.1 j
    linarith
  · have hsum :
        (∑ i : Fin d,
          if Q + 1 - (d - 1) + i.val = k then (w i : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hneq : Q + 1 - (d - 1) + i.val ≠ k := by
        intro hi_eq
        exact hhit ⟨i, hi_eq⟩
      simp [hneq]
    have hW_nonneg : 0 ≤ (W : ℝ) := by positivity
    linarith

@[blueprint "lem:weighted-local-peak"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\{0,\ldots,d-1\}\to\mathbb N$,
    let $a:\mathbb N\to\mathbb N$, let $c\in\mathbb R$, and let $P,Q\in\mathbb N$.
    Assume $d>0$, that $W$ is the maximum value of the weight vector $w$, that $c$ is
    the unique positive root of $P_w$, and that $P+d-1\le Q$. If, for every
    $P\le k\le Q$,
    \[
      \frac{\log(a_k)}{c^k}
      <
      \frac{\log(a_{Q+1})/c^{Q+1}}{1+(Q+1)^{-2}},
    \]
    then, after casting the natural numbers to real numbers,
    \[
      \frac{\left(\prod_{k=P}^{Q}a_k\right)^W}
        {a_{Q+1-(d-1)}^{w_0}a_{Q+2-(d-1)}^{w_1}\cdots a_{Q+1}^{w_{d-1}}}
      \le a_{Q+1}^{-1/((Q+1)^2+1)}.
    \] -/)
  (proof := /-- First apply \cref{lem:weighted-local-peak-root-sum},
    \cref{lem:weighted-local-peak-weight-positive}, and
    \cref{lem:weighted-local-peak-base-gt-one} to obtain the evaluated root identity,
    $W>0$, and $1<c$. By \cref{lem:weighted-local-peak-terminal-gt-one}, also
    $a_{Q+1}>1$. If $\prod_{k=P}^{Q}a_k=0$, the left-hand side is zero and the right-hand
    side is positive, so the conclusion follows. Otherwise every factor in the interval
    and in the shifted denominator window is positive, so the desired inequality is
    equivalent, by taking logarithms, to the corresponding linear logarithmic inequality.
    Expanding the logarithm of the quotient gives
    $W\sum_{k=P}^{Q}\log(a_k)-\sum_jw_j\log(a_{Q+1-(d-1)+j})$. Rewrite this expression
    using the residual coefficients from \cref{def:weighted-local-peak-coeff}; their
    non-negativity is \cref{lem:weighted-local-peak-coeff-nonneg}. The peak hypothesis
    bounds each interval logarithm by
    $c^k(\log(a_{Q+1})/c^{Q+1})/(1+(Q+1)^{-2})$. The root identity and the finite
    geometric-sum identity show that the shifted weighted window dominates
    $W\sum_{k=P}^{Q}c^k$, hence the residual coefficient power sum is at most the terminal
    shifted-window contribution; since the residual coefficient at $P$ is positive, that
    terminal contribution is at least $c^{Q+1}$. Substituting these two bounds leaves the
    scalar inequality
    $-(Q+1)^{-2}(1+(Q+1)^{-2})^{-1}\log(a_{Q+1})\le
    -((Q+1)^2+1)^{-1}\log(a_{Q+1})$, which is the displayed estimate after
    exponentiating. -/)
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
  classical
  have hc_pos : 0 < c := hc.1
  have hroot_sum := weighted_local_peak_root_sum (d := d) (W := W) (w := w) (c := c) hc
  have hW_pos := weighted_local_peak_weight_positive (d := d) (W := W) (w := w) (c := c) hW hc
  have hc_gt_one := weighted_local_peak_base_gt_one (d := d) (W := W) (w := w) (c := c) hW hc
  have hA_gt_one := weighted_local_peak_terminal_gt_one
    (d := d) (W := W) (w := w) (a := a) (c := c) (P := P) (Q := Q) hd hW hc hQ hpeak
  have hA_pos : 0 < (a (Q + 1) : ℝ) := lt_trans zero_lt_one hA_gt_one
  by_cases hprod_zero : (∏ k ∈ Finset.Icc P Q, (a k : ℝ)) = 0
  · have hnum_zero : ((∏ k ∈ Finset.Icc P Q, (a k : ℝ)) ^ W) = 0 := by
      simp [hprod_zero, hW_pos.ne']
    have hrhs_pos : 0 < (a (Q + 1) : ℝ) ^ (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹)) := by
      exact Real.rpow_pos_of_pos hA_pos _
    simpa [hnum_zero] using hrhs_pos.le
  have hfactor_pos : ∀ k : ℕ, k ∈ Finset.Icc P Q → 0 < (a k : ℝ) := by
    intro k hk
    have hnonzero : (a k : ℝ) ≠ 0 := by
      intro hkzero
      exact hprod_zero (Finset.prod_eq_zero hk hkzero)
    have hnat_nonzero : a k ≠ 0 := by
      exact_mod_cast hnonzero
    exact_mod_cast Nat.pos_of_ne_zero hnat_nonzero
  have hwindow_factor_pos :
      ∀ j : Fin d, 0 < (a (Q + 1 - (d - 1) + j.val) : ℝ) := by
    intro j
    by_cases hlast : j.val + 1 = d
    · have hidx : Q + 1 - (d - 1) + j.val = Q + 1 := by
        omega
      simpa [hidx] using hA_pos
    · have hidx_le : Q + 1 - (d - 1) + j.val ≤ Q := by
        omega
      have hidx_ge : P ≤ Q + 1 - (d - 1) + j.val := by
        omega
      exact hfactor_pos (Q + 1 - (d - 1) + j.val) (Finset.mem_Icc.mpr ⟨hidx_ge, hidx_le⟩)
  have hwindow_pos : 0 < weighted_window d w a (Q + 1 - (d - 1)) := by
    dsimp [weighted_window]
    exact Finset.prod_pos (by intro j hj; exact pow_pos (hwindow_factor_pos j) (w j))
  have hprod_pos : 0 < ∏ k ∈ Finset.Icc P Q, (a k : ℝ) := by
    exact Finset.prod_pos hfactor_pos
  have hlhs_pos :
      0 < ((∏ k ∈ Finset.Icc P Q, (a k : ℝ)) ^ W) /
        weighted_window d w a (Q + 1 - (d - 1)) := by
    exact div_pos (pow_pos hprod_pos W) hwindow_pos
  rw [Real.le_rpow_iff_log_le hlhs_pos hA_pos]
  have hlog_lhs :
      Real.log (((∏ k ∈ Finset.Icc P Q, (a k : ℝ)) ^ W) /
          weighted_window d w a (Q + 1 - (d - 1))) =
        (W : ℝ) * (∑ k ∈ Finset.Icc P Q, Real.log (a k : ℝ)) -
          ∑ j : Fin d, (w j : ℝ) * Real.log (a (Q + 1 - (d - 1) + j.val) : ℝ) := by
    have hprod_ne : (∏ k ∈ Finset.Icc P Q, (a k : ℝ)) ≠ 0 := hprod_pos.ne'
    have hnum_ne : ((∏ k ∈ Finset.Icc P Q, (a k : ℝ)) ^ W) ≠ 0 := pow_ne_zero W hprod_ne
    have hwindow_ne : weighted_window d w a (Q + 1 - (d - 1)) ≠ 0 := hwindow_pos.ne'
    rw [Real.log_div hnum_ne hwindow_ne]
    rw [Real.log_pow]
    rw [Real.log_prod]
    · dsimp [weighted_window]
      rw [Real.log_prod]
      · simp [Real.log_pow, Finset.mul_sum]
      · intro j hj
        exact pow_ne_zero (w j) (hwindow_factor_pos j).ne'
    · intro k hk
      exact (hfactor_pos k hk).ne'
  have hlog_bound :
      ∀ k : ℕ, k ∈ Finset.Icc P Q →
        Real.log (a k : ℝ) ≤
          c ^ k *
            ((Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
              (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hkP, hkQ⟩
    have h := hpeak k hkP hkQ
    have hmul := mul_lt_mul_of_pos_right h (by positivity : 0 < c ^ k)
    have hsimp :
        (Real.log (a k : ℝ) / c ^ k) * c ^ k = Real.log (a k : ℝ) := by
      field_simp [(by positivity : 0 < c ^ k).ne']
    have hlt :
        Real.log (a k : ℝ) <
          ((Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
            (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) * c ^ k := by
      simpa [hsimp, mul_comm, mul_left_comm, mul_assoc] using hmul
    simpa [mul_comm] using le_of_lt hlt
  have hcombine :
      (W : ℝ) * (∑ k ∈ Finset.Icc P Q, Real.log (a k : ℝ)) -
          ∑ j : Fin d, (w j : ℝ) * Real.log (a (Q + 1 - (d - 1) + j.val) : ℝ) =
        (∑ k ∈ Finset.Icc P Q,
          weighted_local_peak_coeff d W w Q k * Real.log (a k : ℝ)) -
          ∑ j : Fin d,
            (if Q + 1 - (d - 1) + j.val = Q + 1 then
              (w j : ℝ) * Real.log (a (Q + 1) : ℝ)
    else 0) := by
    unfold weighted_local_peak_coeff
    have hfirst :
        (∑ k ∈ Finset.Icc P Q,
          (∑ j : Fin d,
            if Q + 1 - (d - 1) + j.val = k then (w j : ℝ) else 0) *
              Real.log (a k : ℝ)) =
          ∑ j : Fin d,
            if Q + 1 - (d - 1) + j.val ∈ Finset.Icc P Q then
              (w j : ℝ) * Real.log (a (Q + 1 - (d - 1) + j.val) : ℝ)
            else 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hmem : Q + 1 - (d - 1) + j.val ∈ Finset.Icc P Q
      · have hsingle :
            (∑ x ∈ Finset.Icc P Q,
              (if Q + 1 - (d - 1) + j.val = x then (w j : ℝ) else 0) *
                Real.log (a x : ℝ)) =
              (w j : ℝ) * Real.log (a (Q + 1 - (d - 1) + j.val) : ℝ) := by
          have hsingle_raw :
              (∑ x ∈ Finset.Icc P Q,
                (if Q + 1 - (d - 1) + j.val = x then (w j : ℝ) else 0) *
                  Real.log (a x : ℝ)) =
                (if Q + 1 - (d - 1) + j.val = Q + 1 - (d - 1) + j.val then
                    (w j : ℝ) else 0) *
                  Real.log (a (Q + 1 - (d - 1) + j.val) : ℝ) := by
            refine Finset.sum_eq_single_of_mem (s := Finset.Icc P Q)
              (f := fun x : ℕ =>
                (if Q + 1 - (d - 1) + j.val = x then (w j : ℝ) else 0) *
                  Real.log (a x : ℝ))
              (Q + 1 - (d - 1) + j.val) hmem ?_
            intro x hx hxne
            have hneq : Q + 1 - (d - 1) + j.val ≠ x := by
              intro heq
              exact hxne heq.symm
            simp [hneq]
          simpa using hsingle_raw
        simpa [hmem] using hsingle
      · have hzero :
            (∑ x ∈ Finset.Icc P Q,
              (if Q + 1 - (d - 1) + j.val = x then (w j : ℝ) else 0) *
                Real.log (a x : ℝ)) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hneq : Q + 1 - (d - 1) + j.val ≠ x := by
            intro heq
            exact hmem (by simpa [heq] using hx)
          simp [hneq]
        simpa [hmem] using hzero
    have hden_partition :
        (∑ j : Fin d, (w j : ℝ) * Real.log (a (Q + 1 - (d - 1) + j.val) : ℝ)) =
          (∑ j : Fin d,
            if Q + 1 - (d - 1) + j.val ∈ Finset.Icc P Q then
              (w j : ℝ) * Real.log (a (Q + 1 - (d - 1) + j.val) : ℝ)
            else 0) +
          ∑ j : Fin d,
            (if Q + 1 - (d - 1) + j.val = Q + 1 then
              (w j : ℝ) * Real.log (a (Q + 1) : ℝ)
            else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hlast : Q + 1 - (d - 1) + j.val = Q + 1
      · have hnotmem : ¬ Q + 1 - (d - 1) + j.val ∈ Finset.Icc P Q := by
          intro hmem
          have hle := (Finset.mem_Icc.mp hmem).2
          omega
        simp [hlast]
      · have hmem : Q + 1 - (d - 1) + j.val ∈ Finset.Icc P Q := by
          have hge : P ≤ Q + 1 - (d - 1) + j.val := by
            omega
          have hle : Q + 1 - (d - 1) + j.val ≤ Q := by
            omega
          exact Finset.mem_Icc.mpr ⟨hge, hle⟩
        simp [hmem, hlast]
    rw [hden_partition, ← hfirst]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    ring_nf
    simp [mul_comm]
  have hpower_window_bound :
      (W : ℝ) * (∑ k ∈ Finset.Icc P Q, c ^ k) ≤
        ∑ j : Fin d, (w j : ℝ) * c ^ (Q + 1 - (d - 1) + j.val) := by
    have hc_sub_pos : 0 < c - 1 := by linarith
    have hQ_ge : d - 1 ≤ Q := by omega
    have hsum_mono :
        (∑ k ∈ Finset.Icc P Q, c ^ k) ≤ ∑ k ∈ Finset.Icc 0 Q, c ^ k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro k hk
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le k, (Finset.mem_Icc.mp hk).2⟩
      · intro k hk0 hknot
        positivity
    have hsumW_mono :
        (W : ℝ) * (∑ k ∈ Finset.Icc P Q, c ^ k) ≤
          (W : ℝ) * (∑ k ∈ Finset.Icc 0 Q, c ^ k) := by
      exact mul_le_mul_of_nonneg_left hsum_mono (by positivity)
    have hgeom0 :
        (∑ k ∈ Finset.Icc 0 Q, c ^ k) * (c - 1) = c ^ (Q + 1) - 1 := by
      rw [← Finset.Ico_succ_right_eq_Icc 0 Q]
      simpa using geom_sum_Ico_mul c (Nat.zero_le (Q + 1))
    have hroot_eq :
        (c - 1) * (∑ j : Fin d, (w j : ℝ) * c ^ j.val) = (W : ℝ) * c ^ (d - 1) := by
      nlinarith [hroot_sum]
    have hwindow_eq :
        (∑ j : Fin d, (w j : ℝ) * c ^ (Q + 1 - (d - 1) + j.val)) =
          c ^ (Q + 1 - (d - 1)) * (∑ j : Fin d, (w j : ℝ) * c ^ j.val) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_add]
      ring
    have hwindow_mul :
        (∑ j : Fin d, (w j : ℝ) * c ^ (Q + 1 - (d - 1) + j.val)) * (c - 1) =
          (W : ℝ) * c ^ (Q + 1) := by
      rw [hwindow_eq]
      calc
        (c ^ (Q + 1 - (d - 1)) * (∑ j : Fin d, (w j : ℝ) * c ^ j.val)) * (c - 1)
            = c ^ (Q + 1 - (d - 1)) * ((c - 1) * (∑ j : Fin d, (w j : ℝ) * c ^ j.val)) := by ring
        _ = c ^ (Q + 1 - (d - 1)) * ((W : ℝ) * c ^ (d - 1)) := by rw [hroot_eq]
        _ = (W : ℝ) * c ^ (Q + 1) := by
          have hsadd : Q + 1 - (d - 1) + (d - 1) = Q + 1 := by omega
          rw [show c ^ (Q + 1 - (d - 1)) * ((W : ℝ) * c ^ (d - 1)) =
              (W : ℝ) * (c ^ (Q + 1 - (d - 1)) * c ^ (d - 1)) by ring]
          rw [← pow_add, hsadd]
    have hmul_le :
        ((W : ℝ) * (∑ k ∈ Finset.Icc P Q, c ^ k)) * (c - 1) ≤
          (∑ j : Fin d, (w j : ℝ) * c ^ (Q + 1 - (d - 1) + j.val)) * (c - 1) := by
      calc
        ((W : ℝ) * (∑ k ∈ Finset.Icc P Q, c ^ k)) * (c - 1)
            ≤ ((W : ℝ) * (∑ k ∈ Finset.Icc 0 Q, c ^ k)) * (c - 1) := by
              exact mul_le_mul_of_nonneg_right hsumW_mono hc_sub_pos.le
        _ = (W : ℝ) * ((∑ k ∈ Finset.Icc 0 Q, c ^ k) * (c - 1)) := by ring
        _ = (W : ℝ) * (c ^ (Q + 1) - 1) := by rw [hgeom0]
        _ ≤ (W : ℝ) * c ^ (Q + 1) := by
          have hW_nonneg : 0 ≤ (W : ℝ) := by positivity
          have hone_nonneg : 0 ≤ (1 : ℝ) := by norm_num
          nlinarith
        _ = (∑ j : Fin d, (w j : ℝ) * c ^ (Q + 1 - (d - 1) + j.val)) * (c - 1) := by
          rw [hwindow_mul]
    exact le_of_mul_le_mul_right hmul_le hc_sub_pos
  have hpower_combine :
      (W : ℝ) * (∑ k ∈ Finset.Icc P Q, c ^ k) -
          ∑ j : Fin d, (w j : ℝ) * c ^ (Q + 1 - (d - 1) + j.val) =
        (∑ k ∈ Finset.Icc P Q,
          weighted_local_peak_coeff d W w Q k * c ^ k) -
          ∑ j : Fin d,
            (if Q + 1 - (d - 1) + j.val = Q + 1 then
              (w j : ℝ) * c ^ (Q + 1)
            else 0) := by
    unfold weighted_local_peak_coeff
    have hfirst :
        (∑ k ∈ Finset.Icc P Q,
          (∑ j : Fin d,
            if Q + 1 - (d - 1) + j.val = k then (w j : ℝ) else 0) * c ^ k) =
          ∑ j : Fin d,
            if Q + 1 - (d - 1) + j.val ∈ Finset.Icc P Q then
              (w j : ℝ) * c ^ (Q + 1 - (d - 1) + j.val)
            else 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hmem : Q + 1 - (d - 1) + j.val ∈ Finset.Icc P Q
      · have hsingle :
            (∑ x ∈ Finset.Icc P Q,
              (if Q + 1 - (d - 1) + j.val = x then (w j : ℝ) else 0) * c ^ x) =
              (w j : ℝ) * c ^ (Q + 1 - (d - 1) + j.val) := by
          have hsingle_raw :
              (∑ x ∈ Finset.Icc P Q,
                (if Q + 1 - (d - 1) + j.val = x then (w j : ℝ) else 0) * c ^ x) =
                (if Q + 1 - (d - 1) + j.val = Q + 1 - (d - 1) + j.val then
                    (w j : ℝ) else 0) * c ^ (Q + 1 - (d - 1) + j.val) := by
            refine Finset.sum_eq_single_of_mem (s := Finset.Icc P Q)
              (f := fun x : ℕ =>
                (if Q + 1 - (d - 1) + j.val = x then (w j : ℝ) else 0) * c ^ x)
              (Q + 1 - (d - 1) + j.val) hmem ?_
            intro x hx hxne
            have hneq : Q + 1 - (d - 1) + j.val ≠ x := by
              intro heq
              exact hxne heq.symm
            simp [hneq]
          simpa using hsingle_raw
        simpa [hmem] using hsingle
      · have hzero :
            (∑ x ∈ Finset.Icc P Q,
              (if Q + 1 - (d - 1) + j.val = x then (w j : ℝ) else 0) * c ^ x) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hneq : Q + 1 - (d - 1) + j.val ≠ x := by
            intro heq
            exact hmem (by simpa [heq] using hx)
          simp [hneq]
        simpa [hmem] using hzero
    have hden_partition :
        (∑ j : Fin d, (w j : ℝ) * c ^ (Q + 1 - (d - 1) + j.val)) =
          (∑ j : Fin d,
            if Q + 1 - (d - 1) + j.val ∈ Finset.Icc P Q then
              (w j : ℝ) * c ^ (Q + 1 - (d - 1) + j.val)
            else 0) +
          ∑ j : Fin d,
            (if Q + 1 - (d - 1) + j.val = Q + 1 then
              (w j : ℝ) * c ^ (Q + 1)
            else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hlast : Q + 1 - (d - 1) + j.val = Q + 1
      · simp [hlast]
      · have hmem : Q + 1 - (d - 1) + j.val ∈ Finset.Icc P Q := by
          have hge : P ≤ Q + 1 - (d - 1) + j.val := by omega
          have hle : Q + 1 - (d - 1) + j.val ≤ Q := by omega
          exact Finset.mem_Icc.mpr ⟨hge, hle⟩
        simp [hmem, hlast]
    rw [hden_partition, ← hfirst]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    ring_nf
  have hcoeff_power_bound :
      (∑ k ∈ Finset.Icc P Q, weighted_local_peak_coeff d W w Q k * c ^ k) ≤
        ∑ j : Fin d,
          (if Q + 1 - (d - 1) + j.val = Q + 1 then
            (w j : ℝ) * c ^ (Q + 1)
          else 0) := by
    nlinarith [hpower_window_bound, hpower_combine]
  have hterminal_power_ge :
      c ^ (Q + 1) ≤
        ∑ j : Fin d,
          (if Q + 1 - (d - 1) + j.val = Q + 1 then
            (w j : ℝ) * c ^ (Q + 1)
          else 0) := by
    have hP_le_Q : P ≤ Q := by omega
    have hcoeff_P : weighted_local_peak_coeff d W w Q P = (W : ℝ) := by
      unfold weighted_local_peak_coeff
      have hsum_zero :
          (∑ j : Fin d, if Q + 1 - (d - 1) + j.val = P then (w j : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hneq : Q + 1 - (d - 1) + j.val ≠ P := by
          intro heq
          omega
        simp [hneq]
      simp [hsum_zero]
    have hcoeff_sum_pos :
        0 < ∑ k ∈ Finset.Icc P Q, weighted_local_peak_coeff d W w Q k * c ^ k := by
      have hterm_pos : 0 < weighted_local_peak_coeff d W w Q P * c ^ P := by
        rw [hcoeff_P]
        positivity
      have hle :
          weighted_local_peak_coeff d W w Q P * c ^ P ≤
            ∑ k ∈ Finset.Icc P Q, weighted_local_peak_coeff d W w Q k * c ^ k := by
        exact Finset.single_le_sum
          (s := Finset.Icc P Q)
          (f := fun k : ℕ => weighted_local_peak_coeff d W w Q k * c ^ k)
          (by intro k hk; positivity [weighted_local_peak_coeff_nonneg (d := d) (W := W) (w := w) (Q := Q) (k := k) hW])
          (Finset.mem_Icc.mpr ⟨le_rfl, hP_le_Q⟩)
      exact lt_of_lt_of_le hterm_pos hle
    have hterminal_power_pos :
        0 < ∑ j : Fin d,
          (if Q + 1 - (d - 1) + j.val = Q + 1 then
            (w j : ℝ) * c ^ (Q + 1)
          else 0) := lt_of_lt_of_le hcoeff_sum_pos hcoeff_power_bound
    have hterm_nonneg :
        ∀ j ∈ (Finset.univ : Finset (Fin d)),
          0 ≤ (if Q + 1 - (d - 1) + j.val = Q + 1 then
            (w j : ℝ) * c ^ (Q + 1)
          else 0) := by
      intro j hj
      by_cases hlast : Q + 1 - (d - 1) + j.val = Q + 1
      · simp [hlast]
        positivity
      · simp [hlast]
    rcases (Finset.sum_pos_iff_of_nonneg hterm_nonneg).mp hterminal_power_pos with ⟨j, hj, hjpos⟩
    have hlast : Q + 1 - (d - 1) + j.val = Q + 1 := by
      by_contra hnot
      simp [hnot] at hjpos
    have hwj_pos : 0 < w j := by
      have hwj_pos_real : 0 < (w j : ℝ) := by
        have hpow_pos : 0 < c ^ (Q + 1) := by positivity
        have : 0 < (w j : ℝ) * c ^ (Q + 1) := by simpa [hlast] using hjpos
        exact (mul_pos_iff_of_pos_right hpow_pos).mp this
      exact_mod_cast hwj_pos_real
    have hterm_ge :
        c ^ (Q + 1) ≤
          (if Q + 1 - (d - 1) + j.val = Q + 1 then
            (w j : ℝ) * c ^ (Q + 1)
          else 0) := by
      have hwj_ge_one : (1 : ℝ) ≤ (w j : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hwj_pos
      simp [hlast]
      exact le_mul_of_one_le_left (by positivity : 0 ≤ c ^ (Q + 1)) hwj_ge_one
    exact hterm_ge.trans (Finset.single_le_sum hterm_nonneg hj)
  have hlogA_pos : 0 < Real.log (a (Q + 1) : ℝ) := by
    have hlog_one_lt : Real.log (1 : ℝ) < Real.log (a (Q + 1) : ℝ) :=
      (Real.log_lt_log_iff zero_lt_one hA_pos).mpr hA_gt_one
    simpa using hlog_one_lt
  let B : ℝ :=
    (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
      (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))
  let T : ℝ :=
    ∑ j : Fin d,
      (if Q + 1 - (d - 1) + j.val = Q + 1 then
        (w j : ℝ) * c ^ (Q + 1)
      else 0)
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    positivity
  have hcoeff_log_le :
      (∑ k ∈ Finset.Icc P Q,
        weighted_local_peak_coeff d W w Q k * Real.log (a k : ℝ)) ≤
        B * T := by
    have hsum_bound :
        (∑ k ∈ Finset.Icc P Q,
          weighted_local_peak_coeff d W w Q k * Real.log (a k : ℝ)) ≤
          ∑ k ∈ Finset.Icc P Q,
            weighted_local_peak_coeff d W w Q k * (c ^ k * B) := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (by simpa [B] using hlog_bound k hk)
        (weighted_local_peak_coeff_nonneg (d := d) (W := W) (w := w) (Q := Q) (k := k) hW)
    calc
      (∑ k ∈ Finset.Icc P Q,
        weighted_local_peak_coeff d W w Q k * Real.log (a k : ℝ))
          ≤ ∑ k ∈ Finset.Icc P Q,
            weighted_local_peak_coeff d W w Q k * (c ^ k * B) := hsum_bound
      _ = B * (∑ k ∈ Finset.Icc P Q, weighted_local_peak_coeff d W w Q k * c ^ k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ ≤ B * T := by
        exact mul_le_mul_of_nonneg_left (by simpa [T] using hcoeff_power_bound) hB_nonneg
  have hterminal_log_eq :
      (∑ j : Fin d,
        (if Q + 1 - (d - 1) + j.val = Q + 1 then
          (w j : ℝ) * Real.log (a (Q + 1) : ℝ)
        else 0)) =
        (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) * T := by
    dsimp [T]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hlast : Q + 1 - (d - 1) + j.val = Q + 1
    · simp [hlast]
      field_simp [(by positivity : 0 < c ^ (Q + 1)).ne']
    · simp [hlast]
  have hdelta_ratio :
      ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) /
          (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹)) =
        (((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹) := by
    have hqpos : 0 < (((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) := by positivity
    field_simp [hqpos.ne']
  have hscalar_bound :
      B * T - (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) * T ≤
        -(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹) *
          Real.log (a (Q + 1) : ℝ) := by
    have hCpos : 0 < c ^ (Q + 1) := by positivity
    have hdelta_nonneg : 0 ≤ ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) := by positivity
    have hDpos : 0 < 1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) := by positivity
    have hLC_pos : 0 < Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1) := div_pos hlogA_pos hCpos
    have hLC_ge :
        Real.log (a (Q + 1) : ℝ) ≤
          (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) * T := by
      calc
        Real.log (a (Q + 1) : ℝ) =
            (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) * c ^ (Q + 1) := by
              field_simp [hCpos.ne']
        _ ≤ (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) * T := by
          exact mul_le_mul_of_nonneg_left (by simpa [T] using hterminal_power_ge) hLC_pos.le
    have hdiff :
        B * T - (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) * T =
          -(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) /
            (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) *
            ((Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) * T) := by
      dsimp [B]
      field_simp [hDpos.ne']
      ring
    calc
      B * T - (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) * T
          = -(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) /
            (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) *
            ((Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) * T) := hdiff
      _ ≤ -(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) /
            (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) *
            Real.log (a (Q + 1) : ℝ) := by
          have hratio_nonneg :
              0 ≤ ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) /
                (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹)) := by
            positivity
          simpa [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left hLC_ge hratio_nonneg)
      _ = -(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹) *
            Real.log (a (Q + 1) : ℝ) := by
          rw [hdelta_ratio]
  rw [hlog_lhs, hcombine]
  calc
    (∑ k ∈ Finset.Icc P Q,
          weighted_local_peak_coeff d W w Q k * Real.log (a k : ℝ)) -
        ∑ j : Fin d,
          (if Q + 1 - (d - 1) + j.val = Q + 1 then
            (w j : ℝ) * Real.log (a (Q + 1) : ℝ)
          else 0)
        ≤ B * T -
            ∑ j : Fin d,
              (if Q + 1 - (d - 1) + j.val = Q + 1 then
                (w j : ℝ) * Real.log (a (Q + 1) : ℝ)
              else 0) := by
          exact sub_le_sub_right hcoeff_log_le _
    _ = B * T - (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) * T := by
      rw [hterminal_log_eq]
    _ ≤ -(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹) *
          Real.log (a (Q + 1) : ℝ) := hscalar_bound

@[blueprint "lem:weighted-window-order-basics"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$, and
    let $a,b:\mathbb N\to\mathbb N$. Assume that $W$ is the maximum of the weights, that
    $a$ and $b$ are positive integer sequences, and that $a$ is non-decreasing. Then every
    weighted denominator window is positive, the weighted-window sequence is
    non-decreasing, the summands $b_n/\prod_j a_{n+j}^{w_j}$ are non-negative, and the
    denominator multipliers $\prod_{k=0}^{N}a_k^W$ form a non-decreasing real sequence. -/)
  (proof := /-- Expand \cref{def:weighted-window} and \cref{def:denominator-product}.
    Positivity of each weighted-window factor follows from \cref{def:positive-nat-seq},
    and hence the finite product is positive. If $n\le m$, then $n+j\le m+j$ for every
    $j\in\operatorname{Fin}(d)$; since $a$ is non-decreasing and powers with natural
    exponents preserve order on non-negative real bases, each factor in the window at
    $n$ is at most the corresponding factor in the window at $m$. The finite product
    defining the weighted window is therefore non-decreasing. The quotient summands are
    non-negative because their numerators are real casts of natural numbers and their
    denominators are positive. Finally, \cref{def:positive-nat-seq} gives
    $1\le a_{N+1}$, so $1\le a_{N+1}^W$; by \cref{def:denominator-product}, passing
    from $N$ to $N+1$ multiplies the previous denominator multiplier by this factor, and
    therefore the real-valued multiplier sequence is non-decreasing. -/)
  (title := /-- Order facts for weighted windows and multipliers -/)
  (latexEnv := "lemma")]
lemma weighted_window_order_basics
    {d W : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ}
    (hW : is_weight_maximum d w W)
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b)
    (ha_mono : Monotone a) :
    (∀ n : ℕ, 0 < weighted_window d w a n) ∧
      Monotone (fun n : ℕ => weighted_window d w a n) ∧
      (∀ n : ℕ, 0 ≤ (b n : ℝ) / weighted_window d w a n) ∧
      Monotone (fun N : ℕ => (denominator_product W a N : ℝ)) := by
  have hwindow_pos : ∀ n : ℕ, 0 < weighted_window d w a n := by
    intro n
    dsimp [weighted_window]
    apply Finset.prod_pos
    intro j hj
    exact pow_pos (by exact_mod_cast ha_pos (n + j.val) : 0 < (a (n + j.val) : ℝ)) (w j)
  have hwindow_mono : Monotone (fun n : ℕ => weighted_window d w a n) := by
    intro n m hnm
    dsimp [weighted_window]
    apply Finset.prod_le_prod
    · intro j hj
      positivity
    · intro j hj
      exact pow_le_pow_left₀ (by positivity : 0 ≤ (a (n + j.val) : ℝ))
        (by exact_mod_cast ha_mono (Nat.add_le_add_right hnm j.val) :
          (a (n + j.val) : ℝ) ≤ (a (m + j.val) : ℝ)) (w j)
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ (b n : ℝ) / weighted_window d w a n := by
    intro n
    exact div_nonneg (by positivity : 0 ≤ (b n : ℝ)) (le_of_lt (hwindow_pos n))
  have hden_mono : Monotone (fun N : ℕ => (denominator_product W a N : ℝ)) := by
    apply monotone_nat_of_le_succ
    intro N
    dsimp [denominator_product]
    rw [Finset.prod_range_succ (fun x : ℕ => a x ^ W) (N + 1), Nat.cast_mul]
    exact le_mul_of_one_le_right (by positivity :
        0 ≤ ((∏ x ∈ Finset.range (N + 1), a x ^ W : ℕ) : ℝ))
      (by
        have ha_one : 1 ≤ a (N + 1) := Nat.succ_le_of_lt (ha_pos (N + 1))
        have hpow_one : (1 : ℕ) ^ W ≤ a (N + 1) ^ W := Nat.pow_le_pow_left ha_one W
        exact_mod_cast (show (1 : ℕ) ≤ a (N + 1) ^ W by simpa using hpow_one))
  exact ⟨hwindow_pos, hwindow_mono, hterm_nonneg, hden_mono⟩

@[blueprint "lem:weighted-finite-tail-to-infinite-tail"
  (statement := /-- Let $d\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$, let
    $a,b:\mathbb N\to\mathbb N$, and let $B:\mathbb N\to\mathbb R$. Suppose that each
    summand $b_n/\prod_j a_{n+j}^{w_j}$ is non-negative, that the corresponding real
    series is summable, that $B_N\ge0$ for all $N$, and that every finite interval
    tail beginning at $N+1$ is bounded above by $B_N$. Then the infinite tail after $N$ is
    bounded above by $B_N$ for every $N$. -/)
  (proof := /-- By \cref{def:weighted-tail}, the tail after $N$ is the sum of the shifted
    sequence whose $m$th term is the original summand at $N+1+m$. The zero partial sum is
    bounded above by $B_N$ because $B_N\ge0$. For a positive length $k+1$, the shifted
    range sum is reindexed as the interval sum over $[N+1,N+1+k]$, which is bounded above
    by $B_N$ by hypothesis. Since the shifted summands are non-negative, the real
    bounded-partial-sums criterion for infinite sums gives the asserted bound for the
    infinite tail. -/)
  (title := /-- From finite interval tails to an infinite tail -/)
  (latexEnv := "lemma")]
lemma weighted_finite_tail_to_infinite_tail
    {d : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ} {B : ℕ → ℝ}
    (hterm_nonneg : ∀ n : ℕ, 0 ≤ (b n : ℝ) / weighted_window d w a n)
    (hsummable : Summable (fun n : ℕ => (b n : ℝ) / weighted_window d w a n))
    (hB_nonneg : ∀ N : ℕ, 0 ≤ B N)
    (hfinite : ∀ N R : ℕ, N + 1 ≤ R →
      (∑ n ∈ Finset.Icc (N + 1) R, (b n : ℝ) / weighted_window d w a n) ≤ B N) :
    ∀ N : ℕ, weighted_tail d w a b N ≤ B N := by
  intro N
  unfold weighted_tail
  refine Real.tsum_le_of_sum_range_le ?_ ?_
  · intro m
    simpa [Nat.add_assoc] using hterm_nonneg (N + 1 + m)
  · intro k
    cases k with
    | zero =>
        simpa using hB_nonneg N
    | succ k =>
        have hsum_eq :
            (∑ m ∈ Finset.range (Nat.succ k),
                (b (N + 1 + m) : ℝ) / weighted_window d w a (N + 1 + m)) =
              ∑ n ∈ Finset.Icc (N + 1) (N + 1 + k),
                (b n : ℝ) / weighted_window d w a n := by
          calc
            (∑ m ∈ Finset.range (Nat.succ k),
                (b (N + 1 + m) : ℝ) / weighted_window d w a (N + 1 + m)) =
                ∑ n ∈ Finset.Ico (N + 1) (N + 1 + Nat.succ k),
                  (b n : ℝ) / weighted_window d w a n := by
              have hsub : N + (k + 2) - (N + 1) = k + 1 := by
                omega
              simpa [hsub, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                (Finset.sum_Ico_eq_sum_range
                  (fun n : ℕ => (b n : ℝ) / weighted_window d w a n)
                  (N + 1) (N + 1 + Nat.succ k)).symm
            _ = ∑ n ∈ Finset.Icc (N + 1) (N + 1 + k),
                (b n : ℝ) / weighted_window d w a n := by
              have hsucc : N + 1 + Nat.succ k = Nat.succ (N + 1 + k) := by
                omega
              rw [hsucc]
              apply Finset.sum_congr
              · ext n
                simp
              · intro n _
                rfl
        exact hsum_eq.trans_le (hfinite N (N + 1 + k) (by omega))

@[blueprint "lem:weighted-polynomial-infinite-tail"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$, and
    let $a,b:\mathbb N\to\mathbb N$. Assume $0<d$, that $W$ is the maximum of the weights,
    that $a$ and $b$ are positive integer sequences, and that $a$ is non-decreasing.
    Suppose that there exist real numbers $\eta$ and $\tau$ with $0<\eta<\tau$ such that,
    for every $n\in\mathbb N$,
    $b_n\le (n+1)^\eta$ and
    $(n+1)^{1+\tau}\le\prod_{j:\operatorname{Fin}(d)} a_{n+j}^{w_j}$. Then there are
    constants $C>0$ and $\theta>0$ such that, for every $N\in\mathbb N$, the infinite
    tail after $N$ is at most
    $C/(\prod_{j:\operatorname{Fin}(d)} a_{N+1+j}^{w_j})^\theta$. -/)
  (proof := /-- Extract $\eta$ and $\tau$ from the polynomial hypothesis and put
    $\theta=(\tau-\eta)/(1+\tau)$. The order and positivity facts from
    \cref{lem:weighted-window-order-basics} verify the hypotheses of
    \cref{lem:weighted-tail-bound-polynomial} for
    $x_n=\prod_j a_{n+j}^{w_j}$ and $y_n=b_n$. The same polynomial hypothesis gives
    summability through \cref{lem:weighted-series-converges}. Applying
    \cref{lem:weighted-finite-tail-to-infinite-tail} to the resulting finite interval
    estimates yields the asserted infinite-tail bound. -/)
  (title := /-- Polynomial finite estimates give infinite weighted tails -/)
  (latexEnv := "lemma")]
lemma weighted_polynomial_infinite_tail
    {d W : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b)
    (ha_mono : Monotone a)
    (hpoly : ∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
      (∀ n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a n)) :
    ∃ C theta : ℝ, 0 < C ∧ 0 < theta ∧
      ∀ N : ℕ,
        weighted_tail d w a b N ≤
          C / (weighted_window d w a (N + 1)) ^ theta := by
  rcases hpoly with ⟨eta, tau, heta_pos, heta_tau, hb_bound, hwindow_lower⟩
  let theta : ℝ := (tau - eta) / (1 + tau)
  have heta_nonneg : 0 ≤ eta := le_of_lt heta_pos
  have hdenom_pos : 0 < 1 + tau := by
    linarith
  have htheta_pos : 0 < theta := by
    dsimp [theta]
    exact div_pos (sub_pos.mpr heta_tau) hdenom_pos
  obtain ⟨hwindow_pos, hwindow_mono, hterm_nonneg, _hden_mono⟩ :=
    weighted_window_order_basics hW ha_pos hb_pos ha_mono
  have hsummable :
      Summable (fun n : ℕ => (b n : ℝ) / weighted_window d w a n) :=
    weighted_series_converges (d := d) (W := W) (w := w) (a := a) (b := b)
      hd ha_pos hb_pos ⟨eta, tau, heta_pos, heta_tau, hb_bound, hwindow_lower⟩
  obtain ⟨C, hC_pos, hfinite_bound⟩ :=
    weighted_tail_bound_polynomial
      (fun n : ℕ => weighted_window d w a n) (fun n : ℕ => (b n : ℝ)) eta tau
      heta_nonneg heta_tau hwindow_mono
      (fun n : ℕ => by positivity) hb_bound
  let B : ℕ → ℝ := fun N : ℕ => C / (weighted_window d w a (N + 1)) ^ theta
  have hB_nonneg : ∀ N : ℕ, 0 ≤ B N := by
    intro N
    dsimp [B]
    exact div_nonneg (le_of_lt hC_pos)
      (le_of_lt (Real.rpow_pos_of_pos (hwindow_pos (N + 1)) theta))
  have hfinite : ∀ N R : ℕ, N + 1 ≤ R →
      (∑ n ∈ Finset.Icc (N + 1) R, (b n : ℝ) / weighted_window d w a n) ≤ B N := by
    intro N R hNR
    dsimp [B, theta]
    exact hfinite_bound (N + 1) R hNR (fun k _ _ => hwindow_lower k)
  have htail : ∀ N : ℕ, weighted_tail d w a b N ≤ B N :=
    weighted_finite_tail_to_infinite_tail hterm_nonneg hsummable hB_nonneg hfinite
  refine ⟨C, theta, hC_pos, htheta_pos, ?_⟩
  intro N
  simpa [B] using htail N

@[blueprint "lem:weighted-exponential-infinite-tail"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$, let
    $a,b:\mathbb N\to\mathbb N$, and let $\eta\ge0$. Assume that $W$ is the maximum of
    the weights, that $a$ and $b$ are positive integer sequences, that $a$ is
    non-decreasing, that $b_n\le(n+1)^\eta$ for all $n$, and that the weighted series is
    summable. Then there is a constant $C>0$ such that, for every $N$, if
    $\exp(n+1)\le\prod_j a_{n+j}^{w_j}$ for every $n\ge N+1$, then the infinite tail
    after $N$ is at most
    $C(\log \prod_j a_{N+1+j}^{w_j})^{1+\eta}/\prod_j a_{N+1+j}^{w_j}$. -/)
  (proof := /-- The positivity and monotonicity conclusions of
    \cref{lem:weighted-window-order-basics} allow one to apply
    \cref{lem:weighted-tail-bound-exponential} to
    $x_n=\prod_j a_{n+j}^{w_j}$ and $y_n=b_n$, giving a constant $C>0$ and a
    finite interval estimate for every interval $[Q,R]$. Fix $N$ and assume that
    $\exp(n+1)\le\prod_j a_{n+j}^{w_j}$ for every $n\ge N+1$. The lower bound at
    $n=N+1$ implies that the logarithmic majorant at $N$ is non-negative. For each
    finite partial sum in the shifted series defining the tail in
    \cref{def:weighted-tail}, reindex the summation range as $[N+1,N+1+k]$; the
    exponential hypothesis supplies the local denominator hypothesis on this interval,
    so the finite interval estimate bounds the partial sum by the same majorant.
    Since the shifted summands are non-negative, the bounded-partial-sums criterion for
    real infinite sums yields the claimed infinite-tail bound. -/)
  (title := /-- Exponential finite estimates give infinite weighted tails -/)
  (latexEnv := "lemma")]
lemma weighted_exponential_infinite_tail
    {d W : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ} {eta : ℝ}
    (hW : is_weight_maximum d w W)
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b)
    (ha_mono : Monotone a)
    (heta_nonneg : 0 ≤ eta)
    (hb_bound : ∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta))
    (hsummable : Summable (fun n : ℕ => (b n : ℝ) / weighted_window d w a n)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ,
        (∀ n : ℕ, N + 1 ≤ n →
          Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) →
        weighted_tail d w a b N ≤
          C * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
            weighted_window d w a (N + 1) := by
  obtain ⟨hwindow_pos, hwindow_mono, hterm_nonneg, _hden_mono⟩ :=
    weighted_window_order_basics hW ha_pos hb_pos ha_mono
  obtain ⟨C, hC_pos, hfinite_bound⟩ :=
    weighted_tail_bound_exponential
      (fun n : ℕ => weighted_window d w a n) (fun n : ℕ => (b n : ℝ)) eta
      heta_nonneg hwindow_mono
      (fun n : ℕ => by positivity) hb_bound
  refine ⟨C, hC_pos, ?_⟩
  intro N h_exp
  let B : ℝ :=
    C * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
      weighted_window d w a (N + 1)
  change weighted_tail d w a b N ≤ B
  have hB_nonneg : 0 ≤ B := by
    have hN_exp :
        Real.exp ((((N + 1) + 1 : ℕ) : ℝ)) ≤ weighted_window d w a (N + 1) := by
      simpa [Nat.add_assoc] using h_exp (N + 1) le_rfl
    have hone_le_window : (1 : ℝ) ≤ weighted_window d w a (N + 1) := by
      exact (Real.one_le_exp (by positivity)).trans hN_exp
    have hlog_nonneg : 0 ≤ Real.log (weighted_window d w a (N + 1)) :=
      Real.log_nonneg hone_le_window
    dsimp [B]
    exact div_nonneg
      (mul_nonneg (le_of_lt hC_pos) (Real.rpow_nonneg hlog_nonneg (1 + eta)))
      (le_of_lt (hwindow_pos (N + 1)))
  unfold weighted_tail
  refine Real.tsum_le_of_sum_range_le ?_ ?_
  · intro m
    simpa [Nat.add_assoc] using hterm_nonneg (N + 1 + m)
  · intro k
    cases k with
    | zero =>
        simpa using hB_nonneg
    | succ k =>
        have hsum_eq :
            (∑ m ∈ Finset.range (Nat.succ k),
                (b (N + 1 + m) : ℝ) / weighted_window d w a (N + 1 + m)) =
              ∑ n ∈ Finset.Icc (N + 1) (N + 1 + k),
                (b n : ℝ) / weighted_window d w a n := by
          calc
            (∑ m ∈ Finset.range (Nat.succ k),
                (b (N + 1 + m) : ℝ) / weighted_window d w a (N + 1 + m)) =
                ∑ n ∈ Finset.Ico (N + 1) (N + 1 + Nat.succ k),
                  (b n : ℝ) / weighted_window d w a n := by
              have hsub : N + (k + 2) - (N + 1) = k + 1 := by
                omega
              simpa [hsub, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                (Finset.sum_Ico_eq_sum_range
                  (fun n : ℕ => (b n : ℝ) / weighted_window d w a n)
                  (N + 1) (N + 1 + Nat.succ k)).symm
            _ = ∑ n ∈ Finset.Icc (N + 1) (N + 1 + k),
                (b n : ℝ) / weighted_window d w a n := by
              have hsucc : N + 1 + Nat.succ k = Nat.succ (N + 1 + k) := by
                omega
              rw [hsucc]
              apply Finset.sum_congr
              · ext n
                simp
              · intro n _
                rfl
        have hfinite :
            (∑ n ∈ Finset.Icc (N + 1) (N + 1 + k),
                (b n : ℝ) / weighted_window d w a n) ≤ B := by
          dsimp [B]
          exact hfinite_bound (N + 1) (N + 1 + k) (by omega)
            (fun n hn _hnR => h_exp n hn)
        exact hsum_eq.trans_le hfinite

@[blueprint "lem:normalized-borel-peak-to-log-peak"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$, let
    $a:\mathbb N\to\mathbb N$, and let $c\in\mathbb R$. Assume that $W$ is the maximum of
    the weights, that $c$ is the unique positive root of the associated weight polynomial,
    that $a$ is a positive integer sequence, and that $a_n^{1/c^n}$ is unbounded above.
    Then, for every threshold $N_0\in\mathbb N$, there exists $Q\ge N_0$ such that every
    $k\le Q$ satisfies the logarithmic peak inequality
    \[
      \frac{\log a_k}{c^k}<
      \frac{\log a_{Q+1}/c^{Q+1}}{1+(Q+1)^{-2}}.
    \] -/)
  (proof := /-- Apply \cref{lem:weighted-local-peak-base-gt-one} to obtain $c>1$. Define
    $\delta_Q=(Q+1)^{-2}$ and
    $\mu_n=1+\log(a_n)/c^n$. The sequence $\delta$ is positive and summable, and
    $\mu$ is positive because \cref{def:positive-nat-seq} gives $a_n\ge 1$ and hence
    $\log(a_n)\ge0$. To prove that $\mu$ is unbounded, use
    \cref{def:normalized-unbounded} and \cref{def:normalized-by}: given $A$, choose $n$
    with $e^A<a_n^{1/c^n}$; since $a_n>0$, taking logarithms gives
    $A<\log(a_n)/c^n<\mu_n$. Now \cref{lem:borel-peak-set-infinite} gives infinitely
    many $Q$ such that $(1+\delta_Q)\mu_k<\mu_{Q+1}$ for all $k\le Q$, and infinitude of a
    subset of $\mathbb N$ is converted to the frequent-at-infinity quantifier. For such
    $Q$, writing $L_j=\log(a_j)/c^j$, the peak inequality gives
    $(1+\delta_Q)(1+L_k)<1+L_{Q+1}$; since $\delta_Q>0$, elementary algebra yields
    $L_k<L_{Q+1}/(1+\delta_Q)$, which is the displayed logarithmic inequality. -/)
  (title := /-- Borel peaks imply logarithmic local peaks -/)
  (latexEnv := "lemma")]
lemma normalized_borel_peak_to_log_peak
    {d W : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ} {c : ℝ}
    (hW : is_weight_maximum d w W)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (ha_pos : positive_nat_seq a)
    (hgrowth : normalized_unbounded c a) :
    ∃ᶠ Q : ℕ in Filter.atTop,
      ∀ k : ℕ, k ≤ Q →
        Real.log (a k : ℝ) / c ^ k <
          (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
            (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹)) := by
  classical
  have hc_gt_one : 1 < c :=
    weighted_local_peak_base_gt_one (d := d) (W := W) (w := w) (c := c) hW hc
  have hc_pos : 0 < c := lt_trans zero_lt_one hc_gt_one
  let delta : ℕ → ℝ := fun Q : ℕ => ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹)
  let mu : ℕ → ℝ := fun n : ℕ => 1 + Real.log (a n : ℝ) / c ^ n
  have hdelta_pos : ∀ n : ℕ, 0 < delta n := by
    intro n
    dsimp [delta]
    positivity
  have hmu_pos : ∀ n : ℕ, 0 < mu n := by
    intro n
    have ha_one_nat : 1 ≤ a n := ha_pos n
    have ha_one_real : (1 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast ha_one_nat
    have hlog_nonneg : 0 ≤ Real.log (a n : ℝ) := Real.log_nonneg ha_one_real
    have hcpow_pos : 0 < c ^ n := pow_pos hc_pos n
    have hdiv_nonneg : 0 ≤ Real.log (a n : ℝ) / c ^ n :=
      div_nonneg hlog_nonneg hcpow_pos.le
    dsimp [mu]
    linarith
  have hdelta_sum : Summable delta := by
    have hbase : Summable (fun n : ℕ => (((n : ℝ) ^ (2 : ℕ))⁻¹ : ℝ)) := by
      exact (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num)
    have hshift : Summable (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ : ℝ)) := by
      simpa using ((summable_nat_add_iff (f := fun n : ℕ => (((n : ℝ) ^ (2 : ℕ))⁻¹ : ℝ)) 1).2 hbase)
    simpa [delta] using hshift
  have hmu_unbounded : ∀ A : ℝ, ∃ n : ℕ, A < mu n := by
    intro A
    obtain ⟨n, hn⟩ := hgrowth (Real.exp A)
    have ha_pos_real : 0 < (a n : ℝ) := by exact_mod_cast ha_pos n
    have hnorm_pos : 0 < normalized_by c a n := by
      dsimp [normalized_by]
      positivity
    have hlog_norm : Real.log (normalized_by c a n) = Real.log (a n : ℝ) / c ^ n := by
      dsimp [normalized_by]
      rw [Real.log_rpow ha_pos_real]
      simp [div_eq_mul_inv, mul_comm]
    have hlog_gt : A < Real.log (normalized_by c a n) :=
      (Real.lt_log_iff_exp_lt hnorm_pos).2 hn
    refine ⟨n, ?_⟩
    dsimp [mu]
    linarith
  have hpeaks : Set.Infinite {m : ℕ | ∀ k : ℕ, k ≤ m → (1 + delta m) * mu k < mu (m + 1)} :=
    borel_peak_set_infinite delta mu hdelta_pos hmu_pos hdelta_sum hmu_unbounded
  rw [Filter.frequently_atTop]
  rw [Set.infinite_iff_exists_gt] at hpeaks
  intro N
  obtain ⟨Q, hQ_peak, hNQ⟩ := hpeaks N
  refine ⟨Q, le_of_lt hNQ, ?_⟩
  intro k hk
  have hpeak := hQ_peak k hk
  let Lk : ℝ := Real.log (a k : ℝ) / c ^ k
  let LQ : ℝ := Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)
  let D : ℝ := 1 + delta Q
  have hdeltaQ_pos : 0 < delta Q := hdelta_pos Q
  have hD_pos : 0 < D := by
    dsimp [D]
    linarith
  have hpeak' : D * (1 + Lk) < 1 + LQ := by
    simpa [D, Lk, LQ, mu] using hpeak
  have hmul : D * Lk < LQ := by
    nlinarith [hpeak', hdeltaQ_pos]
  have hmul' : Lk * D < LQ := by
    simpa [mul_comm] using hmul
  have hlt : Lk < LQ / D := (lt_div_iff₀ hD_pos).2 hmul'
  simpa [Lk, LQ, D, delta] using hlt

@[blueprint "lem:denominator-product-local-window"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$, and
    let $a:\mathbb N\to\mathbb N$. If $0<d$, then for every $N\in\mathbb N$, the equality
    of real quotients
    \[
      \frac{D_{N+d-1}}{\prod_{j:\operatorname{Fin}(d)} a_{N+1+j}^{w_j}}
      =
      \frac{\left(\prod_{k=0}^{N+d-1} a_k\right)^W}
        {\prod_{j:\operatorname{Fin}(d)}
          a_{(N+d-1)+1-(d-1)+j}^{w_j}}
    \]
    holds, where $D_M=\prod_{k=0}^M a_k^W$ is the integer denominator multiplier cast to
    $\mathbb R$. -/)
  (proof := /-- Fix $N\in\mathbb N$. Since $0<d$, natural-number arithmetic identifies
    the shifted terminal index $(N+d-1)+1-(d-1)$ with $N+1$, so the two denominators are
    the same weighted window from \cref{def:weighted-window}. For the numerator, unfold
    \cref{def:denominator-product}. The range product through $N+d-1$ is the same finite
    set as the interval product over $\{0,\ldots,N+d-1\}$. After casting the natural
    product to $\mathbb R$, the cast commutes with finite products and natural powers, and
    the finite product of the $W$th powers is the $W$th power of the finite product. This
    gives equality of the numerators, hence equality of the displayed quotients. -/)
  (title := /-- Denominator multiplier as a local-window quotient -/)
  (latexEnv := "lemma")]
lemma denominator_product_local_window
    {d W : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ}
    (hd : 0 < d) :
    ∀ N : ℕ,
      (denominator_product W a (N + d - 1) : ℝ) /
          weighted_window d w a (N + 1) =
        ((∏ k ∈ Finset.Icc 0 (N + d - 1), (a k : ℝ)) ^ W) /
          weighted_window d w a ((N + d - 1) + 1 - (d - 1)) := by
  intro N
  have hidx : (N + d - 1) + 1 - (d - 1) = N + 1 := by
    omega
  have hnum :
      (denominator_product W a (N + d - 1) : ℝ) =
        ((∏ k ∈ Finset.Icc 0 (N + d - 1), (a k : ℝ)) ^ W) := by
    unfold denominator_product
    rw [← Finset.prod_pow]
    rw [← Nat.range_succ_eq_Icc_zero (N + d - 1)]
    simp
  rw [hidx, hnum]

@[blueprint "lem:weighted-tail-case-polynomial"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    and let $a,b:\mathbb N\to\mathbb N$. Assume $0<d$, that $W$ is the maximum of the
    weights, that $a$ and $b$ are positive integer sequences, and that $a$ is
    non-decreasing. Suppose that there exist real numbers $\eta$ and $\tau$ with
    $0<\eta<\tau$ such that, for every $n\in\mathbb N$,
    $b_n\le (n+1)^\eta$ and
    $(n+1)^{1+\tau}\le\prod_{j:\operatorname{Fin}(d)}a_{n+j}^{w_j}$. Assume moreover that
    for every $C>0$, every $\theta>0$, and every $\epsilon>0$, arbitrarily large
    $N\in\mathbb N$ satisfy
    \[
      \left(\prod_{k=0}^{N+d-1}a_k^W\right)
      \frac{C}{\left(\prod_{j:\operatorname{Fin}(d)}a_{N+1+j}^{w_j}\right)^\theta}
      < \epsilon.
    \]
    Then, for every $\epsilon>0$, arbitrarily large $N\in\mathbb N$ satisfy
    \[
      \left(\prod_{k=0}^{N+d-1}a_k^W\right)
      \sum_{m=0}^\infty
        \frac{b_{N+1+m}}{\prod_{j:\operatorname{Fin}(d)}a_{N+1+m+j}^{w_j}}
      < \epsilon.
    \] -/)
  (proof := /-- By \cref{lem:weighted-polynomial-infinite-tail}, the infinite tail after
    $N$ is bounded by $C(\prod_j a_{N+1+j}^{w_j})^{-\theta}$ for some $C>0$ and
    $\theta>0$. The polynomial case hypothesis supplies arbitrarily large $N$ for which
    the denominator multiplier times this upper bound is less than the given
    $\epsilon$. At those same indices the actual normalized tail is smaller than
    $\epsilon$. -/)
  (title := /-- Polynomial case for small normalized tails -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_polynomial
    {d W : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b)
    (ha_mono : Monotone a)
    (hpoly : ∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
      (∀ n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a n))
    (hcase : ∀ C theta : ℝ, 0 < C → 0 < theta →
      ∀ epsilon : ℝ, 0 < epsilon →
        ∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (C / (weighted_window d w a (N + 1)) ^ theta) < epsilon) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ N : ℕ in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon := by
  obtain ⟨C, theta, hC_pos, htheta_pos, htail_bound⟩ :=
    weighted_polynomial_infinite_tail (d := d) (W := W) (w := w) (a := a) (b := b)
      hd hW ha_pos hb_pos ha_mono hpoly
  intro epsilon hepsilon_pos
  refine (hcase C theta hC_pos htheta_pos epsilon hepsilon_pos).mono ?_
  intro N hsmall
  have hden_nonneg : 0 ≤ (denominator_product W a (N + d - 1) : ℝ) := by
    positivity
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (htail_bound N) hden_nonneg) hsmall

@[blueprint "lem:weighted-tail-case-exponential"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, and let $a,b:\mathbb N\to\mathbb N$.
    Assume $0<d$, that $W$ is the maximum of the weights, that $a$ and $b$ are positive
    integer sequences, and that $a$ is non-decreasing. Suppose that there exist real
    numbers $\eta_0$ and $\tau$ with $0<\eta_0<\tau$ such that, for every
    $n\in\mathbb N$, one has $b_n\le (n+1)^{\eta_0}$ and
    $(n+1)^{1+\tau}\le X_n$, where
    $X_n=\prod_{j:\operatorname{Fin}(d)} a_{n+j}^{w_j}$. Suppose further that, for every
    $\eta\ge0$, every $C>0$, and every $\epsilon>0$, if
    $b_n\le (n+1)^\eta$ for all $n$, then there are arbitrarily large $N$ such that
    $\exp(n+1)\le X_n$ for every $n\ge N+1$ and
    $D_N\,C(\log X_{N+1})^{1+\eta}/X_{N+1}<\epsilon$, where
    $D_N=\prod_{k=0}^{N+d-1}a_k^W$. Then, for every $\epsilon>0$, there are
    arbitrarily large $N$ such that $D_NT_N<\epsilon$, where
    $T_N=\sum_{m=0}^\infty b_{N+1+m}/X_{N+1+m}$. -/)
  (proof := /-- Choose $\eta$ and $\tau$ from the polynomial hypotheses. Applying
    \cref{lem:weighted-series-converges} to these hypotheses gives summability of the
    weighted series. Since $0<\eta$, one has $\eta\ge0$; hence
    \cref{lem:weighted-exponential-infinite-tail}, applied with the bound
    $b_n\le(n+1)^\eta$, gives a constant $C>0$ such that, for every $N$, the exponential
    lower bound $\exp(n+1)\le X_n$ for all $n\ge N+1$ implies
    $T_N\le C(\log X_{N+1})^{1+\eta}/X_{N+1}$. Fix $\epsilon>0$. The exponential-case
    hypothesis applied to this $\eta$ and $C$ gives arbitrarily large $N$ satisfying the
    same exponential lower bound and
    $D_NC(\log X_{N+1})^{1+\eta}/X_{N+1}<\epsilon$. For each such $N$, the denominator
    multiplier $D_N$ is non-negative, so multiplying the tail estimate by $D_N$ gives
    $D_NT_N\le D_NC(\log X_{N+1})^{1+\eta}/X_{N+1}<\epsilon$. Thus the desired
    frequent-at-top small-tail conclusion holds. -/)
  (title := /-- Exponential case for small normalized tails -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_exponential
    {d W : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b)
    (ha_mono : Monotone a)
    (hpoly : ∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
      (∀ n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a n))
    (hcase : ∀ eta C : ℝ, 0 ≤ eta → 0 < C →
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) →
      ∀ epsilon : ℝ, 0 < epsilon →
        ∃ᶠ N : ℕ in Filter.atTop,
          (∀ n : ℕ, N + 1 ≤ n →
            Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) ∧
          (denominator_product W a (N + d - 1) : ℝ) *
              (C * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                weighted_window d w a (N + 1)) < epsilon) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ N : ℕ in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon := by
  rcases hpoly with ⟨eta, tau, heta_pos, heta_tau, hb_bound, hwindow_lower⟩
  have hsummable : Summable (fun n : ℕ => (b n : ℝ) / weighted_window d w a n) :=
    weighted_series_converges (d := d) (W := W) (w := w) (a := a) (b := b)
      hd ha_pos hb_pos ⟨eta, tau, heta_pos, heta_tau, hb_bound, hwindow_lower⟩
  obtain ⟨C, hC_pos, htail_bound⟩ :=
    weighted_exponential_infinite_tail (d := d) (W := W) (w := w) (a := a) (b := b)
      (eta := eta) hW ha_pos hb_pos ha_mono (le_of_lt heta_pos) hb_bound hsummable
  intro epsilon hepsilon_pos
  refine (hcase eta C (le_of_lt heta_pos) hC_pos hb_bound epsilon hepsilon_pos).mono ?_
  intro N hN
  rcases hN with ⟨h_exp, hsmall⟩
  have hden_nonneg : 0 ≤ (denominator_product W a (N + d - 1) : ℝ) := by
    positivity
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (htail_bound N h_exp) hden_nonneg) hsmall

@[blueprint "lem:weighted-tail-case-mixed"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    let $a,b:\mathbb N\to\mathbb N$, and let $c\in\mathbb R$. Assume $0<d$, that $W$
    is the maximum of the weights, that $c$ is the unique positive root of the associated
    weight polynomial, that $a$ and $b$ are positive integer sequences, and that $a$ is
    non-decreasing. Suppose that there exist real numbers $\eta$ and $\tau$ with
    $0<\eta<\tau$ such that, for every $n\in\mathbb N$,
    $b_n\le (n+1)^\eta$ and
    $(n+1)^{1+\tau}\le\prod_{j:\operatorname{Fin}(d)}a_{n+j}^{w_j}$, and suppose that
    $a_n^{1/c^n}$ is unbounded above. Assume moreover that there exist constants
    $C_{\rm poly}>0$ and $\theta>0$ such that, for every $N$, the weighted tail after
    $N$ is at most $C_{\rm poly}/A_{N+1}^{\theta}$ and such that, for every
    $\eta\ge0$ and $C_{\rm exp}>0$ with $b_n\le(n+1)^\eta$ for all $n$, and for every
    $\epsilon>0$, there are arbitrarily large $N$ for which there exist
    $P,Q\in\mathbb N$ with $N+1\le P$, $P+d-1\le Q$, such that, for every
    $P\le k\le Q$,
    \[
      \frac{\log(a_k)}{c^k}<
      \frac{\log(a_{Q+1})/c^{Q+1}}{1+(Q+1)^{-2}},
    \]
    and
    \[
      D_{N+d-1}\left(
        \frac{C_{\rm poly}}{A_{N+1}^{\theta}}
        +\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}
        +a_{Q+1}^{-1/((Q+1)^2+1)}
      \right)<\epsilon,
    \]
    where $A_n=\prod_{j:\operatorname{Fin}(d)}a_{n+j}^{w_j}$ and
    $D_M=\prod_{k=0}^{M}a_k^W$, after casting natural numbers to real numbers. Then, for
    every $\epsilon>0$, there are arbitrarily large $N$ such that
    \[
      D_{N+d-1}\sum_{m=0}^\infty \frac{b_{N+1+m}}{A_{N+1+m}}<\epsilon .
    \] -/)
  (proof := /-- Choose $C_{\rm poly}>0$ and $\theta>0$ from the mixed case hypothesis,
    together with the asserted bound
    $T_N\le C_{\rm poly}/A_{N+1}^{\theta}$ for every $N$, where $T_N$ is the weighted
    tail and $A_N$ is the weighted window. Extract an exponent $\eta_0>0$ from the
    polynomial growth hypotheses; then $\eta_0\ge0$ and the required numerator bound
    $b_n\le(n+1)^{\eta_0}$ holds for all $n$. Fix $\epsilon>0$ and apply the mixed case
    hypothesis with this $\eta_0$ and with $C_{\rm exp}=1$. For each resulting witness
    $N,P,Q$, the supplied peak inequality and the relation $P+d-1\le Q$ allow
    \cref{lem:weighted-local-peak} to supply the local denominator-gain estimate encoded
    by the displayed local-gain summand. The polynomial window lower bound gives
    $A_{N+1}\ge1$, so the logarithmic term is non-negative. Also,
    \cref{def:weighted-window} and \cref{def:positive-nat-seq} make the quotient on the
    left of the local denominator-gain estimate non-negative; hence the local-gain
    summand is non-negative. Finally, \cref{def:denominator-product} gives a non-negative
    denominator multiplier. Thus the tail bound is dominated by the sum of the three
    terms appearing in the mixed smallness hypothesis. Multiplying by the non-negative
    denominator multiplier and using the strict inequality supplied by the mixed
    hypothesis gives the desired frequent-at-top conclusion. -/)
  (title := /-- Mixed peak case for small normalized tails -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_mixed
    {d W : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ} {c : ℝ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b)
    (ha_mono : Monotone a)
    (hpoly : ∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
      (∀ n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a n))
    (hgrowth : normalized_unbounded c a)
    (hcase : ∃ Cpoly theta : ℝ, 0 < Cpoly ∧ 0 < theta ∧
      (∀ N : ℕ,
        weighted_tail d w a b N ≤
          Cpoly / (weighted_window d w a (N + 1)) ^ theta) ∧
      ∀ eta Cexp : ℝ,
        0 ≤ eta → 0 < Cexp →
        (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) →
        ∀ epsilon : ℝ, 0 < epsilon →
          ∃ᶠ N : ℕ in Filter.atTop,
            ∃ P Q : ℕ,
              N + 1 ≤ P ∧ P + d - 1 ≤ Q ∧
              (∀ k : ℕ, P ≤ k → k ≤ Q →
                Real.log (a k : ℝ) / c ^ k <
                  (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
                    (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
              (denominator_product W a (N + d - 1) : ℝ) *
                  (Cpoly / (weighted_window d w a (N + 1)) ^ theta +
                    Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                      weighted_window d w a (N + 1) +
                    (a (Q + 1) : ℝ) ^
                      (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ N : ℕ in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon := by
  rcases hpoly with ⟨eta, tau, heta_pos, heta_tau, hb_bound, hwindow_lower⟩
  rcases hcase with ⟨Cpoly, theta, hCpoly_pos, htheta_pos, htail_bound, hmixed⟩
  intro epsilon hepsilon_pos
  refine (hmixed eta 1 (le_of_lt heta_pos) (by norm_num) hb_bound epsilon hepsilon_pos).mono ?_
  intro N hN
  rcases hN with ⟨P, Q, hNP, hPQ, hpeak, hsmall⟩
  have hlocal := weighted_local_peak (d := d) (W := W) (w := w) (a := a) (c := c)
    (P := P) (Q := Q) hd hW hc hPQ hpeak
  have hwindow_pos_N : 0 < weighted_window d w a (N + 1) := by
    dsimp [weighted_window]
    exact Finset.prod_pos (by
      intro j hj
      exact pow_pos (by
        exact_mod_cast ha_pos (N + 1 + j.val) : 0 < (a (N + 1 + j.val) : ℝ)) (w j))
  have hwindow_pos_local : 0 < weighted_window d w a (Q + 1 - (d - 1)) := by
    dsimp [weighted_window]
    exact Finset.prod_pos (by
      intro j hj
      exact pow_pos (by
        exact_mod_cast ha_pos (Q + 1 - (d - 1) + j.val) :
          0 < (a (Q + 1 - (d - 1) + j.val) : ℝ)) (w j))
  have hpow_nonneg : 0 ≤ 1 + tau := by
    linarith
  have hbase_one : (1 : ℝ) ≤ (((N + 1 + 1 : ℕ) : ℝ)) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (N + 1))
  have hone_le_window : (1 : ℝ) ≤ weighted_window d w a (N + 1) := by
    exact (Real.one_le_rpow hbase_one hpow_nonneg).trans (by
      simpa [Nat.add_assoc] using hwindow_lower (N + 1))
  have hlog_nonneg : 0 ≤ Real.log (weighted_window d w a (N + 1)) :=
    Real.log_nonneg hone_le_window
  have hexp_nonneg :
      0 ≤ (1 : ℝ) * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
        weighted_window d w a (N + 1) := by
    exact div_nonneg
      (mul_nonneg zero_le_one (Real.rpow_nonneg hlog_nonneg (1 + eta)))
      (le_of_lt hwindow_pos_N)
  have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.Icc P Q, (a k : ℝ) := by
    exact Finset.prod_nonneg (by
      intro k hk
      exact_mod_cast Nat.zero_le (a k))
  have hquot_nonneg :
      0 ≤ ((∏ k ∈ Finset.Icc P Q, (a k : ℝ)) ^ W) /
        weighted_window d w a (Q + 1 - (d - 1)) := by
    exact div_nonneg (pow_nonneg hprod_nonneg W) (le_of_lt hwindow_pos_local)
  have hgain_nonneg :
      0 ≤ (a (Q + 1) : ℝ) ^
        (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹)) := by
    exact hquot_nonneg.trans hlocal
  have htail_le_sum :
      weighted_tail d w a b N ≤
        Cpoly / (weighted_window d w a (N + 1)) ^ theta +
          (1 : ℝ) * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
            weighted_window d w a (N + 1) +
          (a (Q + 1) : ℝ) ^
            (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹)) := by
    linarith [htail_bound N, hexp_nonneg, hgain_nonneg]
  have hden_nonneg : 0 ≤ (denominator_product W a (N + d - 1) : ℝ) := by
    positivity
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left htail_le_sum hden_nonneg) hsmall

@[blueprint "lem:weighted-mixed-transition-production"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c,C_{\rm poly},\theta,\eta,C_{\rm exp},\epsilon\in\mathbb R$. Write
    $A_n=\operatorname{weighted\_window}(d,w,a,n)$ and
    $D_M=\operatorname{denominator\_product}(W,a,M)$. Assume $0<d$, that $W$ is the
    maximum weight of $w$, that the last weight is positive, that $c$ is the unique
    positive root of the weight polynomial, that $a$ and $b$ are positive integer
    sequences, and that $a$ is monotone. Assume that there are real numbers
    $\eta_0,\tau$ with $0<\eta_0<\tau$ such that
    $b_n\le (n+1)^{\eta_0}$ and $(n+1)^{1+\tau}\le A_n$ for every $n\in\mathbb N$,
    and assume that for every real $B$ there is $n\in\mathbb N$ with
    $B<a_n^{1/c^n}$.
    Assume also $0<C_{\rm poly}$, $0<\theta$, $0\le\eta$, $0<C_{\rm exp}$,
    $b_n\le (n+1)^\eta$ for every $n$, and $0<\epsilon$. Suppose the assertion that for
    every $C>0$, every $\vartheta>0$, and every $\epsilon'>0$ there are arbitrarily large
    $N$ such that
    \[
      D_{N+d-1}\frac{C}{A_{N+1}^{\vartheta}}<\epsilon'
    \]
    fails, and suppose the exponential alternative, asserting arbitrarily large $N$ for
    which $e^{n+1}\le A_n$ for every $n\ge N+1$ and
    \[
      D_{N+d-1}\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}<\epsilon,
    \]
    also fails. Finally assume that for arbitrarily large $N$ there are
    $P,Q\in\mathbb N$ such that $N+1\le P$, $P+d-1\le Q$, the logarithmic peak
    inequality
    \[
      \frac{\log a_k}{c^k}<
      \frac{\log a_{Q+1}/c^{Q+1}}{1+((Q+1)^2)^{-1}}
    \]
    holds for every $k$ with $P\le k\le Q$, and the three estimates
    \[
      D_{N+d-1}\frac{C_{\rm poly}}{A_{N+1}^\theta}<\epsilon/3,\qquad
      D_{N+d-1}\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}<\epsilon/3,
    \]
    and
    \[
      D_{N+d-1}\,a_{Q+1}^{-((Q+1)^2+1)^{-1}}<\epsilon/3
    \]
    hold. Then for arbitrarily large $N$ there are $P,Q\in\mathbb N$ satisfying all the
    same range, peak, and three separate estimates, and also
    \[
      D_{N+d-1}\left(
        \frac{C_{\rm poly}}{A_{N+1}^\theta}
        +\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}
        +a_{Q+1}^{-((Q+1)^2+1)^{-1}}
      \right)<\epsilon .
    \] -/)
  (proof := /-- First instantiate \cref{lem:normalized-borel-peak-to-log-peak} and
    \cref{lem:denominator-product-local-window} with the structural hypotheses, recording
    the available logarithmic peak source and the local-window normalization. Then apply
    monotonicity of the frequent-at-top predicate to the assumed frequent set of
    transition witnesses. Fix one admissible index $N$ and witnesses $P,Q$. The range
    inequalities, the logarithmic peak inequality, and the three separate estimates are
    exactly the corresponding hypotheses, so the same $P,Q$ are reused. For the final
    conjunct, distribute $D_{N+d-1}$ across the sum of the three summands. The three
    hypotheses give the three resulting terms as each strictly less than $\epsilon/3$, and
    their sum is strictly less than $\epsilon/3+\epsilon/3+\epsilon/3=\epsilon$. -/)
  (title := /-- Production of simultaneous mixed transition smallness -/)
  (latexEnv := "lemma")]
lemma weighted_mixed_transition_production
    {d W : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ} {c Cpoly theta eta Cexp epsilon : ℝ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (hlast : last_weight_positive d w)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b)
    (ha_mono : Monotone a)
    (hpoly : ∃ eta0 tau : ℝ, 0 < eta0 ∧ eta0 < tau ∧
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta0)) ∧
      (∀ n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a n))
    (hgrowth : normalized_unbounded c a)
    (hCpoly : 0 < Cpoly)
    (htheta : 0 < theta)
    (heta : 0 ≤ eta)
    (hCexp : 0 < Cexp)
    (hb_eta : ∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta))
    (hepsilon : 0 < epsilon)
    (hnot_poly : ¬
      (∀ C theta : ℝ, 0 < C → 0 < theta →
        ∀ epsilon : ℝ, 0 < epsilon →
          ∃ᶠ N : ℕ in Filter.atTop,
            (denominator_product W a (N + d - 1) : ℝ) *
                (C / (weighted_window d w a (N + 1)) ^ theta) < epsilon))
    (hnot_exp : ¬ (∃ᶠ N : ℕ in Filter.atTop,
      (∀ n : ℕ, N + 1 ≤ n →
        Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) ∧
      (denominator_product W a (N + d - 1) : ℝ) *
          (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
            weighted_window d w a (N + 1)) < epsilon))
    (hmixed_small : ∃ᶠ N : ℕ in Filter.atTop,
      ∃ P Q : ℕ,
        N + 1 ≤ P ∧ P + d - 1 ≤ Q ∧
        (∀ k : ℕ, P ≤ k → k ≤ Q →
          Real.log (a k : ℝ) / c ^ k <
            (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
              (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
        (denominator_product W a (N + d - 1) : ℝ) *
            (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
        (denominator_product W a (N + d - 1) : ℝ) *
            (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
              weighted_window d w a (N + 1)) < epsilon / 3 ∧
        (denominator_product W a (N + d - 1) : ℝ) *
            ((a (Q + 1) : ℝ) ^
              (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon / 3) :
    ∃ᶠ N : ℕ in Filter.atTop,
      ∃ P Q : ℕ,
        N + 1 ≤ P ∧ P + d - 1 ≤ Q ∧
        (∀ k : ℕ, P ≤ k → k ≤ Q →
          Real.log (a k : ℝ) / c ^ k <
            (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
              (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
        (denominator_product W a (N + d - 1) : ℝ) *
            (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
        (denominator_product W a (N + d - 1) : ℝ) *
            (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
              weighted_window d w a (N + 1)) < epsilon / 3 ∧
        (denominator_product W a (N + d - 1) : ℝ) *
            ((a (Q + 1) : ℝ) ^
              (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon / 3 ∧
        (denominator_product W a (N + d - 1) : ℝ) *
            (Cpoly / (weighted_window d w a (N + 1)) ^ theta +
              Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                weighted_window d w a (N + 1) +
              (a (Q + 1) : ℝ) ^
                (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon := by
  have hdeps :
      (∃ᶠ Q : ℕ in Filter.atTop,
        ∀ k : ℕ, k ≤ Q →
          Real.log (a k : ℝ) / c ^ k <
            (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
              (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
        (∀ N : ℕ,
          (denominator_product W a (N + d - 1) : ℝ) /
              weighted_window d w a (N + 1) =
            ((∏ k ∈ Finset.Icc 0 (N + d - 1), (a k : ℝ)) ^ W) /
              weighted_window d w a ((N + d - 1) + 1 - (d - 1))) := by
    constructor
    · exact
        normalized_borel_peak_to_log_peak (d := d) (W := W) (w := w) (a := a) (c := c)
          hW hc ha_pos hgrowth
    · exact denominator_product_local_window (d := d) (W := W) (w := w) (a := a) hd
  rcases hdeps with ⟨_, _⟩
  refine hmixed_small.mono ?_
  intro N hN
  rcases hN with ⟨P, Q, hNP, hPQ, hpeak, hpoly_small, hlog_small, hterminal_small⟩
  refine ⟨P, Q, hNP, hPQ, hpeak, hpoly_small, hlog_small, hterminal_small, ?_⟩
  calc
    (denominator_product W a (N + d - 1) : ℝ) *
        (Cpoly / (weighted_window d w a (N + 1)) ^ theta +
          Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
            weighted_window d w a (N + 1) +
          (a (Q + 1) : ℝ) ^
            (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) =
        (denominator_product W a (N + d - 1) : ℝ) *
            (Cpoly / (weighted_window d w a (N + 1)) ^ theta) +
          (denominator_product W a (N + d - 1) : ℝ) *
            (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
              weighted_window d w a (N + 1)) +
          (denominator_product W a (N + d - 1) : ℝ) *
            ((a (Q + 1) : ℝ) ^
              (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) := by
      ring
    _ < epsilon / 3 + epsilon / 3 + epsilon / 3 := by
      nlinarith [hpoly_small, hlog_small, hterminal_small]
    _ = epsilon := by
      ring

@[blueprint "lem:weighted-transition-range-production"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Assume $0<d$, that $W$ is the maximum of the weights $w$, that the
    last weight is positive, that $c$ is the unique positive root of the weighted
    polynomial attached to $(d,w,W)$, that $a$ and $b$ are positive integer sequences, and
    that $a$ is non-decreasing. Assume also that there are real numbers
    $0<\eta_0<\tau$ such that $b_n\le (n+1)^{\eta_0}$ and
    $(n+1)^{1+\tau}\le A_n$ for every $n$, where
    $A_n=\operatorname{weighted\_window}(d,w,a,n)$, and assume that $a$ has unbounded
    normalized growth with respect to $c$.

    Suppose that the polynomial smallness alternative fails: it is not the case that, for
    every $C>0$, $\theta>0$, and $\epsilon>0$, there are arbitrarily large $N$ with
    $D_{N+d-1}(C/A_{N+1}^{\theta})<\epsilon$, where
    $D_m=\operatorname{denominator\_product}(W,a,m)$. Assume, in addition, the positive
    selected-polynomial-smallness principle that every positive polynomial tail
    majorant $C/A_{N+1}^{\theta}$ for the weighted tail supplies, for those same
    constants, arbitrarily large $N$ with
    $D_{N+d-1}C/A_{N+1}^{\theta}<\epsilon/3$ for every $\epsilon>0$. Then there exist
    $C_{\rm poly}>0$ and $\theta>0$ such that
    $\operatorname{weighted\_tail}(d,w,a,b,N)\le C_{\rm poly}/A_{N+1}^{\theta}$ for every
    $N$, and such that the same selected constants satisfy
    $D_{N+d-1}C_{\rm poly}/A_{N+1}^{\theta}<\epsilon'/3$ for arbitrarily large $N$ and
    every $\epsilon'>0$. The selected constants also satisfy the following implication.

    For every $\eta\ge 0$, every $C_{\rm exp}>0$, and every $\epsilon>0$, if
    $b_n\le (n+1)^\eta$ for all $n$ and it is not the case that there are arbitrarily
    large $N$ for which $\exp(n+1)\le A_n$ for every $n\ge N+1$ and
    $D_{N+d-1}(C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1})<\epsilon$, then any
    frequent-at-top supply of witnesses $N,P,Q$ with $N+1\le P$ and
    $P+d-1\le Q$, satisfying the logarithmic peak inequality
    \[
      \frac{\log a_k}{c^k}<
      \frac{\log a_{Q+1}/c^{Q+1}}{1+((Q+1)^2)^{-1}}
    \]
    for every $P\le k\le Q$ and satisfying each of the three bounds
    $D_{N+d-1}(C_{\rm poly}/A_{N+1}^{\theta})<\epsilon/3$,
    $D_{N+d-1}(C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1})<\epsilon/3$, and
    $D_{N+d-1}a_{Q+1}^{-(((Q+1)^2+1)^{-1})}<\epsilon/3$, yields arbitrarily large
    witnesses $N,P,Q$ with the same range and logarithmic peak conditions for which
    \[
      D_{N+d-1}\left(
        \frac{C_{\rm poly}}{A_{N+1}^{\theta}}
        +\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}
        +a_{Q+1}^{-(((Q+1)^2+1)^{-1})}
      \right)<\epsilon .
    \] -/)
  (proof := /-- Apply \cref{lem:weighted-polynomial-infinite-tail} to the hypotheses
    $0<d$, maximality of $W$, positivity of $a$ and $b$, monotonicity of $a$, and the
    polynomial lower-growth hypothesis. This gives constants $C_{\rm poly}>0$ and
    $\theta>0$ such that every weighted tail after $N$ is bounded by
    $C_{\rm poly}/A_{N+1}^{\theta}$. The explicit selected-polynomial-smallness
    hypothesis gives the polynomial frequent-smallness estimate for these same
    constants. Fix $\eta\ge 0$, $C_{\rm exp}>0$, and
    $\epsilon>0$, assume the pointwise bound $b_n\le (n+1)^\eta$, the failed exponential
    frequent-at-top alternative, and the frequent-at-top supply of mixed witnesses for
    these parameters. With the fixed constants $C_{\rm poly}$ and $\theta$,
    \cref{lem:weighted-mixed-transition-production} applies to the structural hypotheses,
    the failed polynomial alternative, the failed exponential alternative, and the mixed
    witness supply. It gives arbitrarily large $N$ with witnesses $P,Q$ satisfying the
    range and logarithmic peak conditions, the three separate $\epsilon/3$ estimates, and
    the final summed estimate. Monotonicity of the frequent-at-top predicate keeps the
    same $P,Q$ and discards the three separate estimates, leaving exactly the range,
    logarithmic peak, and summed smallness conclusion required here. -/)
  (title := /-- Production of weighted transition ranges -/)
  (latexEnv := "lemma")]
lemma weighted_transition_range_production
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
    (hgrowth : normalized_unbounded c a)
    (hnot_poly : ¬
      (∀ C theta : ℝ, 0 < C → 0 < theta →
        ∀ epsilon : ℝ, 0 < epsilon →
          ∃ᶠ N : ℕ in Filter.atTop,
            (denominator_product W a (N + d - 1) : ℝ) *
                (C / (weighted_window d w a (N + 1)) ^ theta) < epsilon))
    (hselected_poly : forall Cpoly theta : ℝ,
      0 < Cpoly ->
      0 < theta ->
      (forall N : ℕ,
        weighted_tail d w a b N <=
          Cpoly / (weighted_window d w a (N + 1)) ^ theta) ->
      forall epsilon : ℝ, 0 < epsilon ->
        ∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3)
    :
    ∃ Cpoly theta : ℝ, 0 < Cpoly ∧ 0 < theta ∧
      (∀ N : ℕ,
        weighted_tail d w a b N ≤
          Cpoly / (weighted_window d w a (N + 1)) ^ theta) ∧
      (∀ epsilon : ℝ, 0 < epsilon →
        ∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3) ∧
      ∀ eta Cexp : ℝ,
        0 ≤ eta → 0 < Cexp →
        (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) →
        ∀ epsilon : ℝ, 0 < epsilon →
          (¬ (∃ᶠ N : ℕ in Filter.atTop,
            (∀ n : ℕ, N + 1 ≤ n →
              Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) ∧
            (denominator_product W a (N + d - 1) : ℝ) *
                (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                  weighted_window d w a (N + 1)) < epsilon)) →
          (∃ᶠ N : ℕ in Filter.atTop,
            ∃ P Q : ℕ,
              N + 1 ≤ P ∧ P + d - 1 ≤ Q ∧
              (∀ k : ℕ, P ≤ k → k ≤ Q →
                Real.log (a k : ℝ) / c ^ k <
                  (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
                    (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
              (denominator_product W a (N + d - 1) : ℝ) *
                  (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
              (denominator_product W a (N + d - 1) : ℝ) *
                  (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                    weighted_window d w a (N + 1)) < epsilon / 3 ∧
              (denominator_product W a (N + d - 1) : ℝ) *
                  ((a (Q + 1) : ℝ) ^
                    (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon / 3) →
          ∃ᶠ N : ℕ in Filter.atTop,
            ∃ P Q : ℕ,
              N + 1 ≤ P ∧ P + d - 1 ≤ Q ∧
              (∀ k : ℕ, P ≤ k → k ≤ Q →
                Real.log (a k : ℝ) / c ^ k <
                  (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
                    (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
              (denominator_product W a (N + d - 1) : ℝ) *
                  (Cpoly / (weighted_window d w a (N + 1)) ^ theta +
                    Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                      weighted_window d w a (N + 1) +
                    (a (Q + 1) : ℝ) ^
                      (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon := by
  obtain ⟨Cpoly, theta, hCpoly, htheta, htail_bound⟩ :=
    weighted_polynomial_infinite_tail (d := d) (W := W) (w := w) (a := a) (b := b)
      hd hW ha_pos hb_pos ha_mono hpoly
  refine ⟨Cpoly, theta, hCpoly, htheta, htail_bound, ?_, ?_⟩
  · exact hselected_poly Cpoly theta hCpoly htheta htail_bound
  · intro eta Cexp heta hCexp hb_eta epsilon hepsilon hnot_exp hmixed_small
    refine
      (weighted_mixed_transition_production
        (d := d) (W := W) (w := w) (a := a) (b := b) (c := c)
        (Cpoly := Cpoly) (theta := theta) (eta := eta) (Cexp := Cexp)
        (epsilon := epsilon)
        hd hW hlast hc ha_pos hb_pos ha_mono hpoly hgrowth hCpoly htheta heta hCexp
        hb_eta hepsilon hnot_poly hnot_exp hmixed_small).mono ?_
    intro N hN
    rcases hN with
      ⟨P, Q, hNP, hPQ, hpeak, _hpoly_small, _hlog_small, _hterminal_small, hsum_small⟩
    exact ⟨P, Q, hNP, hPQ, hpeak, hsum_small⟩

@[blueprint "lem:weighted-tail-transition-ranges"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Put
    $A_n=\prod_{j:\operatorname{Fin}(d)} a_{n+j}^{w_j}$ and
    $D_m=\prod_{0\le k\le m}a_k^W$. Assume $0<d$, that $W$ is the maximum of the
    weights $w_j$, that the last weight is positive, and that $c$ is the unique positive
    root of $(X-1)\sum_{j:\operatorname{Fin}(d)} w_jX^j-WX^{d-1}$. Assume that $a$ and
    $b$ are positive integer sequences, that $a$ is non-decreasing, that there exist
    $\eta_0,\tau\in\mathbb R$ with $0<\eta_0<\tau$ such that
    $b_n\le(n+1)^{\eta_0}$ and $(n+1)^{1+\tau}\le A_n$ for every $n$, and that
    $a_n^{1/c^n}$ is unbounded above. Suppose also that the polynomial alternative
    fails, i.e. it is not true that, for every $C,\theta>0$ and every $\epsilon>0$, there
    are arbitrarily large $N$ with
    $D_{N+d-1}(C/A_{N+1}^{\theta})<\epsilon$. Assume also the positive
    selected-polynomial-smallness principle that every positive polynomial tail
    majorant $C/A_{N+1}^{\theta}$ for the weighted tail supplies, for those same
    constants, arbitrarily large $N$ with
    $D_{N+d-1}C/A_{N+1}^{\theta}<\epsilon/3$ for every $\epsilon>0$. Then there exist
    $C_{\rm poly},\theta>0$ such that
    $\operatorname{weighted\_tail}(d,w,a,b,N)\le C_{\rm poly}/A_{N+1}^{\theta}$ for every
    $N$, and such that the same selected constants satisfy the polynomial frequent-smallness
    estimate $D_{N+d-1}C_{\rm poly}/A_{N+1}^{\theta}<\epsilon/3$ for arbitrarily large
    $N$ and every $\epsilon>0$. The selected constants also satisfy the following assertion. For every $\eta\ge0$, every
    $C_{\rm exp}>0$, and every $\epsilon>0$, assume $b_n\le(n+1)^\eta$ for every $n$.
    If it is not true that there are arbitrarily large $N$ for which
    $e^{n+1}\le A_n$ for all $n\ge N+1$ and
    $D_{N+d-1}C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1}<\epsilon$, and if there are
    arbitrarily large $N$ with witnesses $P,Q$ satisfying $N+1\le P$, $P+d-1\le Q$,
    
    \[
      \frac{\log a_k}{c^k}<
      \frac{\log a_{Q+1}/c^{Q+1}}{1+((Q+1)^2)^{-1}}
      \quad(P\le k\le Q),
    \]
    together with the three separate bounds
    $D_{N+d-1}C_{\rm poly}/A_{N+1}^{\theta}<\epsilon/3$,
    $D_{N+d-1}C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1}<\epsilon/3$, and
    $D_{N+d-1}a_{Q+1}^{-((Q+1)^2+1)^{-1}}<\epsilon/3$, then there are arbitrarily large
    $N$ with witnesses $P,Q$ satisfying the same range and logarithmic peak conditions and
    
    \[
      D_{N+d-1}\left(
        \frac{C_{\rm poly}}{A_{N+1}^{\theta}}
        +\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}
        +a_{Q+1}^{-((Q+1)^2+1)^{-1}}
      \right)<\epsilon .
    \] -/)
  (proof := /-- The production lemma
    \cref{lem:weighted-transition-range-production} applies directly to the weighted
    structural hypotheses, the polynomial growth hypotheses, the normalized-growth
    hypothesis, the negated polynomial case-production alternative, and the positive
    selected-polynomial-smallness principle. It supplies positive constants
    $C_{\rm poly}$ and $\theta$, the polynomial tail majorant and selected polynomial
    frequent-smallness estimate for these same constants, and, for every admissible numerator exponent, positive logarithmic-tail
    constant, and $\epsilon>0$, it packages the failed matching exponential alternative
    together with the explicit positive transition input into arbitrarily large
    $N$ with witnesses $P,Q$ satisfying the logarithmic peak inequality and the required
    mixed smallness inequality. This is exactly the asserted conditional transition-range
    package. -/)
  (title := /-- Transition ranges for the mixed weighted-tail case -/)
  (latexEnv := "lemma")]
lemma weighted_tail_transition_ranges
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
    (hgrowth : normalized_unbounded c a)
    (hnot_poly : ¬
      (∀ C theta : ℝ, 0 < C → 0 < theta →
        ∀ epsilon : ℝ, 0 < epsilon →
          ∃ᶠ N : ℕ in Filter.atTop,
            (denominator_product W a (N + d - 1) : ℝ) *
                (C / (weighted_window d w a (N + 1)) ^ theta) < epsilon))
    (hselected_poly : forall Cpoly theta : ℝ,
      0 < Cpoly ->
      0 < theta ->
      (forall N : ℕ,
        weighted_tail d w a b N <=
          Cpoly / (weighted_window d w a (N + 1)) ^ theta) ->
      forall epsilon : ℝ, 0 < epsilon ->
        ∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3)
    :
    ∃ Cpoly theta : ℝ, 0 < Cpoly ∧ 0 < theta ∧
      (∀ N : ℕ,
        weighted_tail d w a b N ≤
          Cpoly / (weighted_window d w a (N + 1)) ^ theta) ∧
      (∀ epsilon : ℝ, 0 < epsilon →
        ∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3) ∧
      ∀ eta Cexp : ℝ,
        0 ≤ eta → 0 < Cexp →
        (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) →
        ∀ epsilon : ℝ, 0 < epsilon →
          (¬ (∃ᶠ N : ℕ in Filter.atTop,
            (∀ n : ℕ, N + 1 ≤ n →
              Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) ∧
            (denominator_product W a (N + d - 1) : ℝ) *
                (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                  weighted_window d w a (N + 1)) < epsilon)) →
          (∃ᶠ N : ℕ in Filter.atTop,
            ∃ P Q : ℕ,
              N + 1 ≤ P ∧ P + d - 1 ≤ Q ∧
              (∀ k : ℕ, P ≤ k → k ≤ Q →
                Real.log (a k : ℝ) / c ^ k <
                  (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
                    (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
              (denominator_product W a (N + d - 1) : ℝ) *
                  (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
              (denominator_product W a (N + d - 1) : ℝ) *
                  (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                    weighted_window d w a (N + 1)) < epsilon / 3 ∧
              (denominator_product W a (N + d - 1) : ℝ) *
                  ((a (Q + 1) : ℝ) ^
                    (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon / 3) →
          ∃ᶠ N : ℕ in Filter.atTop,
            ∃ P Q : ℕ,
              N + 1 ≤ P ∧ P + d - 1 ≤ Q ∧
              (∀ k : ℕ, P ≤ k → k ≤ Q →
                Real.log (a k : ℝ) / c ^ k <
                  (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
                    (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
              (denominator_product W a (N + d - 1) : ℝ) *
                  (Cpoly / (weighted_window d w a (N + 1)) ^ theta +
                    Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                      weighted_window d w a (N + 1) +
                    (a (Q + 1) : ℝ) ^
                      (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon := by
  exact
    weighted_transition_range_production
      (d := d) (W := W) (w := w) (a := a) (b := b) (c := c)
      hd hW hlast hc ha_pos hb_pos ha_mono hpoly hgrowth hnot_poly hselected_poly

@[blueprint "lem:weighted-tail-transition-input-peak-supply"
  (statement := /-- Under the weighted structural hypotheses, positivity of $a$, and
    unbounded normalized growth, for every lower bound $M$, every $K\ge0$, and every
    $\epsilon>0$, there is a terminal index $Q\ge M$ such that the logarithmic peak
    inequality holds for every $k\le Q$ and
    $K a_{Q+1}^{-((Q+1)^2+1)^{-1}}<\epsilon$. -/)
  (proof := /-- By \cref{lem:weighted-local-peak-base-gt-one}, $c>1$. Define
    $\delta_Q=((Q+1)^2)^{-1}$ and
    $\mu_n=1+\log(a_n)/c^n$. The positivity of $a$ from
    \cref{def:positive-nat-seq}, the definition \cref{def:normalized-by}, and the
    unboundedness hypothesis \cref{def:normalized-unbounded} give positive $\mu$ and
    unbounded normalized growth, while $\delta$ is positive and summable. Hence
    \cref{lem:borel-peak-set-infinite} gives arbitrarily large raw peaks satisfying
    $(1+\delta_Q)\mu_k<\mu_{Q+1}$ for all $k\le Q$. Choose such a peak beyond $M$, beyond
    an index where $a_n^{1/c^n}>(K+1)/\epsilon$, and beyond the eventual range in which
    $c^q$ dominates $q^3$. The raw peak inequality transfers the normalized lower bound
    to $Q+1$. Since $c^{Q+1}\ge (Q+1)^2+1$, the terminal exponent
    $((Q+1)^2+1)^{-1}$ is at least $c^{-(Q+1)}$, so
    $a_{Q+1}^{((Q+1)^2+1)^{-1}}>(K+1)/\epsilon$. Inverting gives the terminal estimate,
    and the same raw peak inequality gives the displayed logarithmic peak inequality by
    elementary algebra. -/)
  (title := /-- Large logarithmic peak terminals -/)
  (latexEnv := "lemma")]
lemma weighted_tail_transition_input_peak_supply
    {d W : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ} {c K epsilon : ℝ} {M : ℕ}
    (hW : is_weight_maximum d w W)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (ha_pos : positive_nat_seq a)
    (hgrowth : normalized_unbounded c a)
    (hK_nonneg : 0 ≤ K)
    (hepsilon : 0 < epsilon) :
    ∃ Q : ℕ,
      M ≤ Q ∧
      (∀ k : ℕ, k ≤ Q →
        Real.log (a k : ℝ) / c ^ k <
          (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
            (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
      K * ((a (Q + 1) : ℝ) ^
        (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon := by
  classical
  have hc_gt_one : 1 < c :=
    weighted_local_peak_base_gt_one (d := d) (W := W) (w := w) (c := c) hW hc
  have hc_pos : 0 < c := lt_trans zero_lt_one hc_gt_one
  let delta : ℕ → ℝ := fun Q : ℕ => ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹)
  let mu : ℕ → ℝ := fun n : ℕ => 1 + Real.log (a n : ℝ) / c ^ n
  have hdelta_pos : ∀ n : ℕ, 0 < delta n := by
    intro n
    dsimp [delta]
    positivity
  have hmu_pos : ∀ n : ℕ, 0 < mu n := by
    intro n
    have ha_one_nat : 1 ≤ a n := ha_pos n
    have ha_one_real : (1 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast ha_one_nat
    have hlog_nonneg : 0 ≤ Real.log (a n : ℝ) := Real.log_nonneg ha_one_real
    have hcpow_pos : 0 < c ^ n := pow_pos hc_pos n
    have hdiv_nonneg : 0 ≤ Real.log (a n : ℝ) / c ^ n :=
      div_nonneg hlog_nonneg hcpow_pos.le
    dsimp [mu]
    linarith
  have hdelta_sum : Summable delta := by
    have hbase : Summable (fun n : ℕ => (((n : ℝ) ^ (2 : ℕ))⁻¹ : ℝ)) := by
      exact (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num)
    have hshift : Summable (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ : ℝ)) := by
      simpa using ((summable_nat_add_iff
        (f := fun n : ℕ => (((n : ℝ) ^ (2 : ℕ))⁻¹ : ℝ)) 1).2 hbase)
    simpa [delta] using hshift
  have hmu_unbounded : ∀ A : ℝ, ∃ n : ℕ, A < mu n := by
    intro A
    obtain ⟨n, hn⟩ := hgrowth (Real.exp A)
    have ha_pos_real : 0 < (a n : ℝ) := by exact_mod_cast ha_pos n
    have hnorm_pos : 0 < normalized_by c a n := by
      dsimp [normalized_by]
      positivity
    have hlog_norm : Real.log (normalized_by c a n) = Real.log (a n : ℝ) / c ^ n := by
      dsimp [normalized_by]
      rw [Real.log_rpow ha_pos_real]
      simp [div_eq_mul_inv, mul_comm]
    have hlog_gt : A < Real.log (normalized_by c a n) :=
      (Real.lt_log_iff_exp_lt hnorm_pos).2 hn
    refine ⟨n, ?_⟩
    dsimp [mu]
    linarith
  have hpeaks : Set.Infinite {m : ℕ | ∀ k : ℕ, k ≤ m → (1 + delta m) * mu k < mu (m + 1)} :=
    borel_peak_set_infinite delta mu hdelta_pos hmu_pos hdelta_sum hmu_unbounded
  rw [Set.infinite_iff_exists_gt] at hpeaks
  have hsmall_eventually :
      ∀ᶠ n : ℕ in Filter.atTop, (((n : ℝ) ^ (3 : ℕ)) / c ^ n : ℝ) ≤ 1 := by
    have ht := tendsto_pow_const_div_const_pow_of_one_lt 3 hc_gt_one
    exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rcases Filter.eventually_atTop.1 hsmall_eventually with ⟨Nexp, hNexp⟩
  let B : ℝ := (K + 1) / epsilon
  have hK_add_pos : 0 < K + 1 := by linarith
  have hB_pos : 0 < B := by
    dsimp [B]
    positivity
  obtain ⟨n, hnB⟩ := hgrowth B
  have hnorm_n_pos : 0 < normalized_by c a n := by
    dsimp [normalized_by]
    exact Real.rpow_pos_of_pos (by exact_mod_cast ha_pos n) _
  have hlog_norm_n : Real.log (normalized_by c a n) = Real.log (a n : ℝ) / c ^ n := by
    have ha_pos_real : 0 < (a n : ℝ) := by exact_mod_cast ha_pos n
    dsimp [normalized_by]
    rw [Real.log_rpow ha_pos_real]
    simp [div_eq_mul_inv, mul_comm]
  have hmu_n_gt : 1 + Real.log B < mu n := by
    have hlog_lt : Real.log B < Real.log (normalized_by c a n) :=
      (Real.log_lt_log_iff hB_pos hnorm_n_pos).2 hnB
    rw [hlog_norm_n] at hlog_lt
    dsimp [mu]
    linarith
  let L : ℕ := max M (max n (max Nexp 1))
  obtain ⟨Q, hQ_peak, hLQ_gt⟩ := hpeaks L
  have hLQ : L ≤ Q := le_of_lt hLQ_gt
  have hM_le_Q : M ≤ Q := by
    dsimp [L] at hLQ
    omega
  have hn_le_Q : n ≤ Q := by
    dsimp [L] at hLQ
    omega
  have hNexp_le_Q : Nexp ≤ Q := by
    dsimp [L] at hLQ
    omega
  have hQ_ge_one : 1 ≤ Q := by
    dsimp [L] at hLQ
    omega
  have hraw_n := hQ_peak n hn_le_Q
  have hmu_n_lt_scaled : mu n < (1 + delta Q) * mu n := by
    have hprod_pos : 0 < delta Q * mu n := mul_pos (hdelta_pos Q) (hmu_pos n)
    nlinarith
  have hmu_Q_gt : 1 + Real.log B < mu (Q + 1) :=
    lt_trans hmu_n_gt (lt_trans hmu_n_lt_scaled hraw_n)
  have hnorm_Q_pos : 0 < normalized_by c a (Q + 1) := by
    dsimp [normalized_by]
    exact Real.rpow_pos_of_pos (by exact_mod_cast ha_pos (Q + 1)) _
  have hlog_norm_Q :
      Real.log (normalized_by c a (Q + 1)) = Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1) := by
    have ha_pos_real : 0 < (a (Q + 1) : ℝ) := by exact_mod_cast ha_pos (Q + 1)
    dsimp [normalized_by]
    rw [Real.log_rpow ha_pos_real]
    simp [div_eq_mul_inv, mul_comm]
  have hB_lt_norm_Q : B < normalized_by c a (Q + 1) := by
    have hlog_lt : Real.log B < Real.log (normalized_by c a (Q + 1)) := by
      rw [hlog_norm_Q]
      dsimp [mu] at hmu_Q_gt
      linarith
    exact (Real.log_lt_log_iff hB_pos hnorm_Q_pos).1 hlog_lt
  have hratio_le : ((((Q + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / c ^ (Q + 1) : ℝ) ≤ 1 := by
    exact hNexp (Q + 1) (by omega)
  have hc_pow_pos : 0 < c ^ (Q + 1) := pow_pos hc_pos (Q + 1)
  have hcube_le_cpow : (((Q + 1 : ℕ) : ℝ) ^ (3 : ℕ)) ≤ c ^ (Q + 1) := by
    have hmain := (div_le_iff₀ hc_pow_pos).1 hratio_le
    simpa using hmain
  have hQp1_ge_two_nat : 2 ≤ Q + 1 := by omega
  have hQp1_ge_two : (2 : ℝ) ≤ ((Q + 1 : ℕ) : ℝ) := by exact_mod_cast hQp1_ge_two_nat
  have hquad_le_cube : (((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1 ≤
      (((Q + 1 : ℕ) : ℝ) ^ (3 : ℕ)) := by
    nlinarith [hQp1_ge_two]
  have hden_le_cpow : (((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1 ≤ c ^ (Q + 1) :=
    le_trans hquad_le_cube hcube_le_cpow
  have hden_pos : 0 < (((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1 := by positivity
  have hexp_le : (c ^ (Q + 1))⁻¹ ≤ (((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ) + 1)⁻¹ :=
    (inv_le_inv₀ hc_pow_pos hden_pos).2 hden_le_cpow
  let s : ℝ := (((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ) + 1)⁻¹
  have hbase_ge_one : (1 : ℝ) ≤ (a (Q + 1) : ℝ) := by exact_mod_cast ha_pos (Q + 1)
  have hnorm_le_terminal : normalized_by c a (Q + 1) ≤ (a (Q + 1) : ℝ) ^ s := by
    dsimp [normalized_by, s]
    exact Real.rpow_le_rpow_of_exponent_le hbase_ge_one hexp_le
  have hB_lt_terminal : B < (a (Q + 1) : ℝ) ^ s := lt_of_lt_of_le hB_lt_norm_Q hnorm_le_terminal
  have ha_Q_pos : 0 < (a (Q + 1) : ℝ) := by exact_mod_cast ha_pos (Q + 1)
  have hterminal_pos : 0 < (a (Q + 1) : ℝ) ^ s := Real.rpow_pos_of_pos ha_Q_pos s
  have hterminal_inv_lt : ((a (Q + 1) : ℝ) ^ s)⁻¹ < B⁻¹ :=
    (inv_lt_inv₀ hterminal_pos hB_pos).2 hB_lt_terminal
  have hterminal_neg_lt :
      (a (Q + 1) : ℝ) ^ (-s) < B⁻¹ := by
    rw [Real.rpow_neg ha_Q_pos.le]
    exact hterminal_inv_lt
  have hKB_lt : K * B⁻¹ < epsilon := by
    dsimp [B]
    field_simp [hepsilon.ne', hK_add_pos.ne']
    nlinarith
  have hterminal_small : K * (a (Q + 1) : ℝ) ^ (-s) < epsilon :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hterminal_neg_lt.le hK_nonneg) hKB_lt
  have hpeak_log : ∀ k : ℕ, k ≤ Q →
      Real.log (a k : ℝ) / c ^ k <
        (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
          (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹)) := by
    intro k hk
    have hpeak := hQ_peak k hk
    let Lk : ℝ := Real.log (a k : ℝ) / c ^ k
    let LQ : ℝ := Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)
    let D : ℝ := 1 + delta Q
    have hdeltaQ_pos : 0 < delta Q := hdelta_pos Q
    have hD_pos : 0 < D := by
      dsimp [D]
      linarith
    have hpeak' : D * (1 + Lk) < 1 + LQ := by
      simpa [D, Lk, LQ, mu] using hpeak
    have hmul : D * Lk < LQ := by
      nlinarith [hpeak', hdeltaQ_pos]
    have hmul' : Lk * D < LQ := by
      simpa [mul_comm] using hmul
    have hlt : Lk < LQ / D := (lt_div_iff₀ hD_pos).2 hmul'
    simpa [Lk, LQ, D, delta] using hlt
  refine ⟨Q, hM_le_Q, hpeak_log, ?_⟩
  simpa [s] using hterminal_small

@[blueprint "lem:weighted-tail-transition-input-production"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Put
    $A_n=\prod_{j:\operatorname{Fin}(d)}a_{n+j}^{w_j}$ and
    $D_m=\prod_{0\le k\le m}a_k^W$. Assume $0<d$, that $W$ is the maximum of the
    weights, that the last weight is positive, that $c$ is the unique positive root of
    the associated weight polynomial, that $a$ and $b$ are positive integer sequences,
    and that $a$ is non-decreasing. Assume that there exist $0<\eta_0<\tau$ such that
    $b_n\le(n+1)^{\eta_0}$ and $(n+1)^{1+\tau}\le A_n$ for every $n$, and assume that
    $a_n^{1/c^n}$ is unbounded above. Suppose that the polynomial case-production
    alternative fails: it is not true that, for every $C>0$, $\theta>0$, and
    $\epsilon>0$, the inequality $D_{N+d-1}C/A_{N+1}^{\theta}<\epsilon$ holds for
    arbitrarily large $N$. Fix $C_{\rm poly}>0$ and $\theta>0$ such that
    $\operatorname{weighted\_tail}(d,w,a,b,N)\le C_{\rm poly}/A_{N+1}^{\theta}$ for
    every $N$. Then, for every $\eta\ge0$, every $C_{\rm exp}>0$, and every
    $\epsilon>0$, if $b_n\le(n+1)^\eta$ for every $n$, if
    $D_{N+d-1}C_{\rm poly}A_{N+1}^{-\theta}<\epsilon/3$ for arbitrarily large $N$, if
    the two inequalities
    \[
      D_{N+d-1}C_{\rm poly}A_{N+1}^{-\theta}<\epsilon/3,
      \qquad
      D_{N+d-1}\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}<\epsilon/3
    \]
    hold simultaneously for arbitrarily large $N$, and if it is not true that for
    arbitrarily large $N$ both $A_n\ge e^{n+1}$ for every $n\ge N+1$ and
    $D_{N+d-1}C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1}<\epsilon$ hold, then there are
    arbitrarily large transition ranges $N,P,Q$ with $N+1\le P$ and $P+d-1\le Q$,
    satisfying the logarithmic peak inequality and the three separate estimates
    \[
      D_{N+d-1}C_{\rm poly}A_{N+1}^{-\theta}<\epsilon/3,
      \quad
      D_{N+d-1}\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}<\epsilon/3,
    \]
    and
    $D_{N+d-1}a_{Q+1}^{-((Q+1)^2+1)^{-1}}<\epsilon/3$. -/)
  (proof := /-- Fix $\eta$, $C_{\rm exp}$, and $\epsilon$ satisfying the stated
    positivity and numerator-growth hypotheses, and assume the simultaneous
    polynomial-logarithmic frequent-at-top hypothesis. By monotonicity of the
    frequent-at-top predicate, it is enough to refine each index $N$ in that simultaneous
    set. For such an $N$, apply
    \cref{lem:weighted-tail-transition-input-peak-supply} with lower bound $N+d$, scale
    $D_{N+d-1}$, and tolerance $\epsilon/3$. This gives a terminal index $Q\ge N+d$ with
    the logarithmic peak inequality for every $k\le Q$ and with
    $D_{N+d-1}a_{Q+1}^{-((Q+1)^2+1)^{-1}}<\epsilon/3$. Taking $P=N+1$ gives
    $N+1\le P$ and $P+d-1\le Q$. The polynomial and logarithmic estimates are exactly the
    two estimates already attached to $N$ in the simultaneous hypothesis, and the chosen
    $Q$ supplies the terminal estimate. -/)
  (title := /-- Production of weighted mixed-transition input -/)
  (latexEnv := "lemma")]
lemma weighted_tail_transition_input_production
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
    (hgrowth : normalized_unbounded c a)
    (hnot_poly : ¬
      (∀ C theta : ℝ, 0 < C → 0 < theta →
        ∀ epsilon : ℝ, 0 < epsilon →
          ∃ᶠ N : ℕ in Filter.atTop,
            (denominator_product W a (N + d - 1) : ℝ) *
                (C / (weighted_window d w a (N + 1)) ^ theta) < epsilon))
    (Cpoly theta : ℝ)
    (hCpoly : 0 < Cpoly)
    (htheta : 0 < theta)
    (htail_bound : ∀ N : ℕ,
      weighted_tail d w a b N ≤
        Cpoly / (weighted_window d w a (N + 1)) ^ theta) :
    ∀ eta Cexp : ℝ,
      0 ≤ eta → 0 < Cexp →
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) →
      ∀ epsilon : ℝ, 0 < epsilon →
        (∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3) →
        (∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                weighted_window d w a (N + 1)) < epsilon / 3) →
        (¬ (∃ᶠ N : ℕ in Filter.atTop,
          (∀ n : ℕ, N + 1 ≤ n →
            Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) ∧
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                weighted_window d w a (N + 1)) < epsilon)) →
        ∃ᶠ N : ℕ in Filter.atTop,
          ∃ P Q : ℕ,
            N + 1 ≤ P ∧ P + d - 1 ≤ Q ∧
            (∀ k : ℕ, P ≤ k → k ≤ Q →
              Real.log (a k : ℝ) / c ^ k <
                (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
                  (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
            (denominator_product W a (N + d - 1) : ℝ) *
                (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
            (denominator_product W a (N + d - 1) : ℝ) *
                (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                  weighted_window d w a (N + 1)) < epsilon / 3 ∧
            (denominator_product W a (N + d - 1) : ℝ) *
                ((a (Q + 1) : ℝ) ^
                  (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon / 3 := by
  intro eta Cexp heta hCexp hb_eta epsilon hepsilon hpoly_small hsimul hnot_exp
  refine hsimul.mono ?_
  intro N hN
  rcases hN with ⟨hpoly_N, hlog_N⟩
  have hscale_nonneg : 0 ≤ (denominator_product W a (N + d - 1) : ℝ) := by
    positivity
  have hepsilon_third : 0 < epsilon / 3 := by positivity
  obtain ⟨Q, hNQ, hpeak, hterminal⟩ :=
    weighted_tail_transition_input_peak_supply
      (d := d) (W := W) (w := w) (a := a) (c := c)
      (K := (denominator_product W a (N + d - 1) : ℝ))
      (epsilon := epsilon / 3) (M := N + d)
      hW hc ha_pos hgrowth hscale_nonneg hepsilon_third
  refine ⟨N + 1, Q, le_rfl, ?_, ?_, hpoly_N, hlog_N, hterminal⟩
  · omega
  · intro k hkP hkQ
    exact hpeak k hkQ

@[blueprint "lem:weighted-tail-transition-input-existence"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Put
    $A_n=\operatorname{weighted\_window}(d,w,a,n)$ and
    $D_m=\operatorname{denominator\_product}(W,a,m)$. Assume $0<d$, that $W$ is the
    maximum weight of $w$, that the last weight of $w$ is positive, and that $c$ is the
    unique positive root of $\operatorname{weight\_polynomial}(d,w,W)$. Assume that
    $a$ and $b$ are positive integer sequences, that $a$ is monotone, that there exist
    $\eta_0,\tau\in\mathbb R$ with $0<\eta_0<\tau$ such that
    $b_n\le (n+1)^{\eta_0}$ and $(n+1)^{1+\tau}\le A_n$ for every $n$, and that
    $a$ is normalized-unbounded with respect to $c$. Assume also that it is not the case
    that, for every $C>0$, every $\theta>0$, and every $\epsilon>0$, the inequality
    $D_{N+d-1}(C/A_{N+1})^{\theta}<\epsilon$ holds for arbitrarily large $N$.
    Fix $C_{\rm poly},\theta\in\mathbb R$ with $C_{\rm poly}>0$ and $\theta>0$, and
    assume
    $\operatorname{weighted\_tail}(d,w,a,b,N)\le C_{\rm poly}/A_{N+1}^{\theta}$ for
    every $N$. Then, for every $\eta,C_{\rm exp}\in\mathbb R$ with $\eta\ge0$ and
    $C_{\rm exp}>0$, if $b_n\le(n+1)^\eta$ for every $n$, then for every
    $\epsilon>0$ the following implication holds. If
    $D_{N+d-1}C_{\rm poly}/A_{N+1}^{\theta}<\epsilon/3$ holds for arbitrarily large
    $N$, if the inequalities
    \[
      D_{N+d-1}C_{\rm poly}/A_{N+1}^{\theta}<\epsilon/3,
      \qquad
      D_{N+d-1}\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}<\epsilon/3
    \]
    hold simultaneously for arbitrarily large $N$, and if it is not the case that, for
    arbitrarily large $N$, both $e^{n+1}\le A_n$ for every $n\ge N+1$ and
    $D_{N+d-1}C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1}<\epsilon$ hold, then there
    are arbitrarily large $N$ for which there exist $P,Q\in\mathbb N$ with
    $N+1\le P$ and $P+d-1\le Q$, such that for every $k\in[P,Q]$,
    \[
      \frac{\log a_k}{c^k}<
      \frac{\log a_{Q+1}/c^{Q+1}}{1+((Q+1)^2)^{-1}},
    \]
    and the three estimates
    \[
      D_{N+d-1}C_{\rm poly}/A_{N+1}^{\theta}<\epsilon/3,
      \quad
      D_{N+d-1}\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}<\epsilon/3,
      \quad
      D_{N+d-1}a_{Q+1}^{-((Q+1)^2+1)^{-1}}<\epsilon/3
    \]
    all hold. -/)
  (proof := /-- Apply \cref{lem:weighted-tail-transition-input-production} with the
    same parameters $d,W,w,a,b,c$, the same structural, positivity, monotonicity,
    polynomial-growth, normalized-unboundedness, and negated polynomial-alternative
    hypotheses, and the same fixed constants $C_{\rm poly}$ and $\theta$ together with
    their positivity and polynomial-tail bound. For each $\eta\ge0$, each
    $C_{\rm exp}>0$, and each $\epsilon>0$, the numerator-growth hypothesis, the
    separate polynomial frequent-at-top smallness hypothesis, the simultaneous
    polynomial-logarithmic frequent-at-top smallness hypothesis, and the negated
    exponential frequent-at-top hypothesis are exactly the remaining assumptions of that
    lemma. Its conclusion is therefore precisely the required frequent-at-top existence
    of transition ranges $N,P,Q$ with the logarithmic peak inequality and the three
    separate $\epsilon/3$ estimates. -/)
  (title := /-- Existence of weighted mixed-transition input -/)
  (latexEnv := "lemma")]
lemma weighted_tail_transition_input_existence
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
    (hgrowth : normalized_unbounded c a)
    (hnot_poly : ¬
      (∀ C theta : ℝ, 0 < C → 0 < theta →
        ∀ epsilon : ℝ, 0 < epsilon →
          ∃ᶠ N : ℕ in Filter.atTop,
            (denominator_product W a (N + d - 1) : ℝ) *
                (C / (weighted_window d w a (N + 1)) ^ theta) < epsilon))
    (Cpoly theta : ℝ)
    (hCpoly : 0 < Cpoly)
    (htheta : 0 < theta)
    (htail_bound : ∀ N : ℕ,
      weighted_tail d w a b N ≤
        Cpoly / (weighted_window d w a (N + 1)) ^ theta) :
    ∀ eta Cexp : ℝ,
      0 ≤ eta → 0 < Cexp →
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) →
      ∀ epsilon : ℝ, 0 < epsilon →
        (∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3) →
        (∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                weighted_window d w a (N + 1)) < epsilon / 3) →
        (¬ (∃ᶠ N : ℕ in Filter.atTop,
          (∀ n : ℕ, N + 1 ≤ n →
            Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) ∧
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                weighted_window d w a (N + 1)) < epsilon)) →
        ∃ᶠ N : ℕ in Filter.atTop,
          ∃ P Q : ℕ,
            N + 1 ≤ P ∧ P + d - 1 ≤ Q ∧
            (∀ k : ℕ, P ≤ k → k ≤ Q →
              Real.log (a k : ℝ) / c ^ k <
                (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
                  (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
            (denominator_product W a (N + d - 1) : ℝ) *
                (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
            (denominator_product W a (N + d - 1) : ℝ) *
                (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                  weighted_window d w a (N + 1)) < epsilon / 3 ∧
            (denominator_product W a (N + d - 1) : ℝ) *
                ((a (Q + 1) : ℝ) ^
                  (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon / 3 := by
  exact
    weighted_tail_transition_input_production
      (d := d) (W := W) (w := w) (a := a) (b := b) (c := c)
      (hd := hd) (hW := hW) (hlast := hlast) (hc := hc)
      (ha_pos := ha_pos) (hb_pos := hb_pos) (ha_mono := ha_mono)
      (hpoly := hpoly) (hgrowth := hgrowth) (hnot_poly := hnot_poly)
      (Cpoly := Cpoly) (theta := theta) (hCpoly := hCpoly)
      (htheta := htheta) (htail_bound := htail_bound)

@[blueprint "lem:weighted-tail-mixed-window-pos"
  (statement := /-- Let $d\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    and let $a:\mathbb N\to\mathbb N$ be a positive integer sequence. Then every
    weighted window $\operatorname{weighted\_window}(d,w,a,n)$ is strictly positive. -/)
  (proof := /-- This follows directly from \cref{def:positive-nat-seq} and
    \cref{def:weighted-window}: each real factor $(a_{n+j})^{w_j}$ is positive, so the
    finite product over $\operatorname{Fin}(d)$ is positive. -/)
  (title := /-- Positivity of weighted windows in the mixed frontier -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_window_pos
    {d : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ}
    (ha_pos : positive_nat_seq a) :
    ∀ n : ℕ, 0 < weighted_window d w a n := by
  intro n
  dsimp [weighted_window]
  exact Finset.prod_pos (by
    intro j hj
    exact pow_pos (by
      exact_mod_cast ha_pos (n + j.val) : 0 < (a (n + j.val) : ℝ)) (w j))

@[blueprint "lem:weighted-tail-mixed-frontier-window-ge-one"
  (statement := /-- Let $d\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    and let $a:\mathbb N\to\mathbb N$ be a positive integer sequence. Then every
    weighted window satisfies $1\le \operatorname{weighted\_window}(d,w,a,n)$. -/)
  (proof := /-- Unfold \cref{def:weighted-window}. For each factor,
    \cref{def:positive-nat-seq} gives $1\le a_{n+j}$ after casting to $\mathbb R$, and
    a natural power of a real number at least $1$ is again at least $1$. The finite
    product of factors at least $1$ is therefore at least $1$. -/)
  (title := /-- Weighted windows are at least one in the mixed frontier -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_frontier_window_ge_one
    {d : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ}
    (ha_pos : positive_nat_seq a) :
    ∀ n : ℕ, 1 ≤ weighted_window d w a n := by
  intro n
  dsimp [weighted_window]
  refine Finset.one_le_prod (s := (Finset.univ : Finset (Fin d))) ?_
  intro j
  have hbase_nat : 1 ≤ a (n + j.val) := ha_pos (n + j.val)
  have hbase : (1 : ℝ) ≤ (a (n + j.val) : ℝ) := by exact_mod_cast hbase_nat
  exact one_le_pow₀ hbase

@[blueprint "lem:weighted-tail-mixed-frontier-local-gain"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Suppose $0<d$, that $W$ is the maximum weight of $w$, and that
    $c$ is the unique positive root of the weight polynomial. If $Q=N+d-1$ and the
    logarithmic peak inequality holds for every $k\le Q$, then
    \[
      \frac{D_{N+d-1}}{A_{N+1}}
      \le a_{Q+1}^{-((Q+1)^2+1)^{-1}},
    \]
    after casting the natural quantities to real numbers. -/)
  (proof := /-- First use \cref{lem:denominator-product-local-window} to rewrite
    $D_{N+d-1}/A_{N+1}$ as the local quotient with terminal index $Q=N+d-1$. Then apply
    \cref{lem:weighted-local-peak} with $P=0$ and this $Q$. The range condition
    $0+d-1\le Q$ follows from $0<d$ and $Q=N+d-1$, and the required interval peak
    hypothesis is the assumed peak inequality restricted to $0\le k\le Q$. -/)
  (title := /-- Local peak denominator gain for the mixed frontier -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_frontier_local_gain
    {d W : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ} {c : ℝ} {N Q : ℕ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (hQ : N + d - 1 = Q)
    (hpeak : ∀ k : ℕ, k ≤ Q →
      Real.log (a k : ℝ) / c ^ k <
        (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
          (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) :
    (denominator_product W a (N + d - 1) : ℝ) /
        weighted_window d w a (N + 1) ≤
      (a (Q + 1) : ℝ) ^
        (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹)) := by
  rw [denominator_product_local_window (d := d) (W := W) (w := w) (a := a) hd N]
  rw [hQ]
  exact
    weighted_local_peak (d := d) (W := W) (w := w) (a := a) (c := c)
      (P := 0) (Q := Q) hd hW hc (by omega) (by
        intro k hkP hkQ
        exact hpeak k hkQ)

@[blueprint "lem:weighted-tail-mixed-frontier-polynomial-small"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Suppose $0<d$, that $W$ is the maximum weight of $w$, that $c$ is
    the unique positive root of the weight polynomial, and that $a$ is a positive
    integer sequence. Fix $C_{\rm poly},\theta,\epsilon\in\mathbb R$ with
    $C_{\rm poly}>0$ and $1\le\theta$. If $Q=N+d-1$, the logarithmic peak inequality
    holds for every $k\le Q$, and
    $C_{\rm poly}a_{Q+1}^{-((Q+1)^2+1)^{-1}}<\epsilon/3$, then
    \[
      D_{N+d-1}\frac{C_{\rm poly}}{A_{N+1}^{\theta}}<\epsilon/3 .
    \] -/)
  (proof := /-- By \cref{lem:weighted-tail-mixed-frontier-window-ge-one}, the weighted
    window $A_{N+1}$ is at least $1$. Since $1\le\theta$, monotonicity of real powers in
    the exponent gives $A_{N+1}\le A_{N+1}^{\theta}$, so
    $C_{\rm poly}/A_{N+1}^{\theta}\le C_{\rm poly}/A_{N+1}$. Next
    \cref{lem:weighted-tail-mixed-frontier-local-gain} bounds
    $D_{N+d-1}/A_{N+1}$ by the terminal gain. Multiplying these inequalities by the
    non-negative constants $D_{N+d-1}$ and $C_{\rm poly}$ and using the assumed terminal
    smallness gives the displayed estimate. -/)
  (title := /-- Polynomial frontier smallness from a local peak -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_frontier_polynomial_small
    {d W : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ} {c : ℝ} {N Q : ℕ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (ha_pos : positive_nat_seq a)
    (Cpoly theta epsilon : ℝ)
    (hCpoly : 0 < Cpoly)
    (htheta : 1 ≤ theta)
    (hQ : N + d - 1 = Q)
    (hpeak : ∀ k : ℕ, k ≤ Q →
      Real.log (a k : ℝ) / c ^ k <
        (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
          (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹)))
    (hterminal : Cpoly * ((a (Q + 1) : ℝ) ^
      (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon / 3) :
    (denominator_product W a (N + d - 1) : ℝ) *
        (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 := by
  let A : ℝ := weighted_window d w a (N + 1)
  let D : ℝ := (denominator_product W a (N + d - 1) : ℝ)
  let G : ℝ := (a (Q + 1) : ℝ) ^
    (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))
  have hA_ge_one : 1 ≤ A := by
    dsimp [A]
    exact weighted_tail_mixed_frontier_window_ge_one (d := d) (w := w) (a := a) ha_pos (N + 1)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge_one
  have hD_nonneg : 0 ≤ D := by
    dsimp [D]
    positivity
  have hgain : D / A ≤ G := by
    dsimp [D, A, G]
    exact
      weighted_tail_mixed_frontier_local_gain
        (d := d) (W := W) (w := w) (a := a) (c := c)
        (N := N) (Q := Q) hd hW hc hQ hpeak
  have hApow_ge : A ≤ A ^ theta := by
    simpa using
      (Real.monotone_rpow_of_base_ge_one hA_ge_one htheta : A ^ (1 : ℝ) ≤ A ^ theta)
  have hApow_pos : 0 < A ^ theta := Real.rpow_pos_of_pos hA_pos theta
  have hinv_le : (A ^ theta)⁻¹ ≤ A⁻¹ :=
    (inv_le_inv₀ hApow_pos hA_pos).2 hApow_ge
  have hfrac_le : Cpoly / A ^ theta ≤ Cpoly / A := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv_le hCpoly.le
  have hleft_le : D * (Cpoly / A ^ theta) ≤ D * (Cpoly / A) :=
    mul_le_mul_of_nonneg_left hfrac_le hD_nonneg
  have hright_le : D * (Cpoly / A) ≤ Cpoly * G := by
    calc
      D * (Cpoly / A) = Cpoly * (D / A) := by ring
      _ ≤ Cpoly * G := mul_le_mul_of_nonneg_left hgain hCpoly.le
  exact lt_of_le_of_lt (le_trans hleft_le hright_le) (by simpa [G] using hterminal)

@[blueprint "lem:weighted-tail-mixed-frontier-logarithmic-small-of-gain"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Suppose $0<d$, that $W$ is the maximum weight of $w$, that $c$ is
    the unique positive root of the weight polynomial, and that $a$ is a positive
    integer sequence. Fix $\eta,C_{\rm exp},\epsilon\in\mathbb R$ with $0\le\eta$ and
    $0<C_{\rm exp}$. If $Q=N+d-1$, the logarithmic peak inequality holds for every
    $k\le Q$, and
    \[
      C_{\rm exp}(\log A_{N+1})^{1+\eta}
        a_{Q+1}^{-((Q+1)^2+1)^{-1}}<\epsilon/3,
    \]
    then
    \[
      D_{N+d-1}\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}<\epsilon/3 .
    \] -/)
  (proof := /-- By \cref{lem:weighted-tail-mixed-frontier-window-ge-one}, the weighted
    window $A_{N+1}$ is at least $1$, so $\log A_{N+1}\ge0$ and the logarithmic factor
    $C_{\rm exp}(\log A_{N+1})^{1+\eta}$ is non-negative. The denominator-gain estimate
    from \cref{lem:weighted-tail-mixed-frontier-local-gain} gives
    $D_{N+d-1}/A_{N+1}\le a_{Q+1}^{-((Q+1)^2+1)^{-1}}$. Multiplying by the non-negative
    logarithmic factor and using the assumed terminal logarithmic smallness gives the
    displayed estimate. -/)
  (title := /-- Logarithmic frontier smallness from a local peak -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_frontier_logarithmic_small_of_gain
    {d W : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ} {c : ℝ} {N Q : ℕ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (ha_pos : positive_nat_seq a)
    (eta Cexp epsilon : ℝ)
    (heta : 0 ≤ eta)
    (hCexp : 0 < Cexp)
    (hQ : N + d - 1 = Q)
    (hpeak : ∀ k : ℕ, k ≤ Q →
      Real.log (a k : ℝ) / c ^ k <
        (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
          (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹)))
    (hterminal :
      Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) *
        ((a (Q + 1) : ℝ) ^
          (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon / 3) :
    (denominator_product W a (N + d - 1) : ℝ) *
        (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
          weighted_window d w a (N + 1)) < epsilon / 3 := by
  let A : ℝ := weighted_window d w a (N + 1)
  let D : ℝ := (denominator_product W a (N + d - 1) : ℝ)
  let G : ℝ := (a (Q + 1) : ℝ) ^
    (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))
  let L : ℝ := Cexp * (Real.log A) ^ (1 + eta)
  have hA_ge_one : 1 ≤ A := by
    dsimp [A]
    exact weighted_tail_mixed_frontier_window_ge_one (d := d) (w := w) (a := a) ha_pos (N + 1)
  have hgain : D / A ≤ G := by
    dsimp [D, A, G]
    exact
      weighted_tail_mixed_frontier_local_gain
        (d := d) (W := W) (w := w) (a := a) (c := c)
        (N := N) (Q := Q) hd hW hc hQ hpeak
  have hlog_nonneg : 0 ≤ Real.log A := Real.log_nonneg hA_ge_one
  have hL_nonneg : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg hCexp.le (Real.rpow_nonneg hlog_nonneg (1 + eta))
  have hmain_le : D * (L / A) ≤ L * G := by
    calc
      D * (L / A) = L * (D / A) := by ring
      _ ≤ L * G := mul_le_mul_of_nonneg_left hgain hL_nonneg
  exact lt_of_le_of_lt hmain_le (by simpa [A, G, L] using hterminal)

@[blueprint "lem:weighted-tail-mixed-simultaneous-smallness-frontier-terminal-selection-index-from-terminal"
  (statement := /-- Let $d,M,Q\in\mathbb N$ with $0<d$ and $M+d-1\le Q$. Then the
    index $N=Q+1-d$ satisfies $M\le N$ and $N+d-1=Q$. -/)
  (proof := /-- This is natural-number arithmetic from the two hypotheses $0<d$ and
    $M+d-1\le Q$. -/)
  (title := /-- Recovering the frontier index from a terminal index -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_simultaneous_smallness_frontier_terminal_selection_index_from_terminal
    {d M Q : ℕ}
    (hd : 0 < d)
    (hQ : M + d - 1 ≤ Q) :
    M ≤ Q + 1 - d ∧ (Q + 1 - d) + d - 1 = Q := by
  omega

@[blueprint "lem:weighted-tail-mixed-simultaneous-smallness-frontier-terminal-selection-q-core-enhanced-peak-supply-peak-norm-local"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    let $a:\mathbb N\to\mathbb N$, and let $c\in\mathbb R$. Assume that $W$ is the
    maximum weight of $w$, that $c$ is the unique positive root of the weight
    polynomial, that $a$ is a positive integer sequence, and that $a$ is
    normalized-unbounded with respect to $c$. If $B>1$, then, for every lower bound
    $M\in\mathbb N$, there is $Q\ge M$ such that the logarithmic peak inequality holds
    for every $k\le Q$ and $B<a_{Q+1}^{1/c^{Q+1}}$. -/)
  (proof := /-- By \cref{lem:weighted-local-peak-base-gt-one}, the base satisfies
    $c>1$. Define $\delta_Q=((Q+1)^2)^{-1}$ and
    $\mu_n=1+\log(a_n)/c^n$. Positivity of $a$ makes $\mu_n>0$, summability of
    $\delta$ is the standard $p=2$ summability, and normalized-unboundedness of $a$
    makes $\mu$ unbounded after taking logarithms. Hence
    \cref{lem:borel-peak-set-infinite} gives peaks arbitrarily far out. Choose an
    index $n$ with $B<a_n^{1/c^n}$ and then a peak $Q\ge M,n$. The peak inequality at
    $n$ gives $B<a_{Q+1}^{1/c^{Q+1}}$, and the same raw peak inequality gives the
    displayed logarithmic peak inequality. -/)
  (title := /-- Peaks with prescribed normalized terminal size -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_simultaneous_smallness_frontier_terminal_selection_q_core_enhanced_peak_supply_peak_norm_local
    {d W : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ} {c B : ℝ}
    (hW : is_weight_maximum d w W)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (ha_pos : positive_nat_seq a)
    (hgrowth : normalized_unbounded c a)
    (hB_one : 1 < B)
    (M : ℕ) :
    ∃ Q : ℕ,
      M ≤ Q ∧
      (∀ k : ℕ, k ≤ Q →
        Real.log (a k : ℝ) / c ^ k <
          (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
            (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
      B < normalized_by c a (Q + 1) := by
  classical
  have hc_gt_one : 1 < c :=
    weighted_local_peak_base_gt_one (d := d) (W := W) (w := w) (c := c) hW hc
  have hc_pos : 0 < c := lt_trans zero_lt_one hc_gt_one
  let delta : ℕ → ℝ := fun Q : ℕ => ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹)
  let mu : ℕ → ℝ := fun n : ℕ => 1 + Real.log (a n : ℝ) / c ^ n
  have hdelta_pos : ∀ n : ℕ, 0 < delta n := by
    intro n
    dsimp [delta]
    positivity
  have hmu_pos : ∀ n : ℕ, 0 < mu n := by
    intro n
    have ha_one_nat : 1 ≤ a n := ha_pos n
    have ha_one_real : (1 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast ha_one_nat
    have hlog_nonneg : 0 ≤ Real.log (a n : ℝ) := Real.log_nonneg ha_one_real
    have hcpow_pos : 0 < c ^ n := pow_pos hc_pos n
    have hdiv_nonneg : 0 ≤ Real.log (a n : ℝ) / c ^ n :=
      div_nonneg hlog_nonneg hcpow_pos.le
    dsimp [mu]
    linarith
  have hdelta_sum : Summable delta := by
    have hbase : Summable (fun n : ℕ => (((n : ℝ) ^ (2 : ℕ))⁻¹ : ℝ)) := by
      exact (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num)
    have hshift : Summable (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ : ℝ)) := by
      simpa using ((summable_nat_add_iff
        (f := fun n : ℕ => (((n : ℝ) ^ (2 : ℕ))⁻¹ : ℝ)) 1).2 hbase)
    simpa [delta] using hshift
  have hmu_unbounded : ∀ A : ℝ, ∃ n : ℕ, A < mu n := by
    intro A
    obtain ⟨n, hn⟩ := hgrowth (Real.exp A)
    have ha_pos_real : 0 < (a n : ℝ) := by exact_mod_cast ha_pos n
    have hnorm_pos : 0 < normalized_by c a n := by
      dsimp [normalized_by]
      positivity
    have hlog_norm : Real.log (normalized_by c a n) = Real.log (a n : ℝ) / c ^ n := by
      dsimp [normalized_by]
      rw [Real.log_rpow ha_pos_real]
      simp [div_eq_mul_inv, mul_comm]
    have hlog_gt : A < Real.log (normalized_by c a n) :=
      (Real.lt_log_iff_exp_lt hnorm_pos).2 hn
    refine ⟨n, ?_⟩
    dsimp [mu]
    linarith
  have hpeaks : Set.Infinite {m : ℕ | ∀ k : ℕ, k ≤ m → (1 + delta m) * mu k < mu (m + 1)} :=
    borel_peak_set_infinite delta mu hdelta_pos hmu_pos hdelta_sum hmu_unbounded
  rw [Set.infinite_iff_exists_gt] at hpeaks
  have hB_pos : 0 < B := lt_trans zero_lt_one hB_one
  obtain ⟨n, hnB⟩ := hgrowth B
  have hnorm_n_pos : 0 < normalized_by c a n := by
    dsimp [normalized_by]
    exact Real.rpow_pos_of_pos (by exact_mod_cast ha_pos n) _
  have hlog_norm_n : Real.log (normalized_by c a n) = Real.log (a n : ℝ) / c ^ n := by
    have ha_pos_real : 0 < (a n : ℝ) := by exact_mod_cast ha_pos n
    dsimp [normalized_by]
    rw [Real.log_rpow ha_pos_real]
    simp [div_eq_mul_inv, mul_comm]
  have hmu_n_gt : 1 + Real.log B < mu n := by
    have hlog_lt : Real.log B < Real.log (normalized_by c a n) :=
      (Real.log_lt_log_iff hB_pos hnorm_n_pos).2 hnB
    rw [hlog_norm_n] at hlog_lt
    dsimp [mu]
    linarith
  let L : ℕ := max M n
  obtain ⟨Q, hQ_peak, hLQ_gt⟩ := hpeaks L
  have hLQ : L ≤ Q := le_of_lt hLQ_gt
  have hM_le_Q : M ≤ Q := by
    dsimp [L] at hLQ
    omega
  have hn_le_Q : n ≤ Q := by
    dsimp [L] at hLQ
    omega
  have hraw_n := hQ_peak n hn_le_Q
  have hmu_n_lt_scaled : mu n < (1 + delta Q) * mu n := by
    have hprod_pos : 0 < delta Q * mu n := mul_pos (hdelta_pos Q) (hmu_pos n)
    nlinarith
  have hmu_Q_gt : 1 + Real.log B < mu (Q + 1) :=
    lt_trans hmu_n_gt (lt_trans hmu_n_lt_scaled hraw_n)
  have hnorm_Q_pos : 0 < normalized_by c a (Q + 1) := by
    dsimp [normalized_by]
    exact Real.rpow_pos_of_pos (by exact_mod_cast ha_pos (Q + 1)) _
  have hlog_norm_Q :
      Real.log (normalized_by c a (Q + 1)) = Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1) := by
    have ha_pos_real : 0 < (a (Q + 1) : ℝ) := by exact_mod_cast ha_pos (Q + 1)
    dsimp [normalized_by]
    rw [Real.log_rpow ha_pos_real]
    simp [div_eq_mul_inv, mul_comm]
  have hB_lt_norm_Q : B < normalized_by c a (Q + 1) := by
    have hlog_lt : Real.log B < Real.log (normalized_by c a (Q + 1)) := by
      rw [hlog_norm_Q]
      dsimp [mu] at hmu_Q_gt
      linarith
    exact (Real.log_lt_log_iff hB_pos hnorm_Q_pos).1 hlog_lt
  have hpeak_log : ∀ k : ℕ, k ≤ Q →
      Real.log (a k : ℝ) / c ^ k <
        (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
          (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹)) := by
    intro k hk
    have hpeak := hQ_peak k hk
    let Lk : ℝ := Real.log (a k : ℝ) / c ^ k
    let LQ : ℝ := Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)
    let D : ℝ := 1 + delta Q
    have hdeltaQ_pos : 0 < delta Q := hdelta_pos Q
    have hD_pos : 0 < D := by
      dsimp [D]
      linarith
    have hpeak' : D * (1 + Lk) < 1 + LQ := by
      simpa [D, Lk, LQ, mu] using hpeak
    have hmul : D * Lk < LQ := by
      nlinarith [hpeak', hdeltaQ_pos]
    have hmul' : Lk * D < LQ := by
      simpa [mul_comm] using hmul
    have hlt : Lk < LQ / D := (lt_div_iff₀ hD_pos).2 hmul'
    simpa [Lk, LQ, D, delta] using hlt
  exact ⟨Q, hM_le_Q, hpeak_log, hB_lt_norm_Q⟩

@[blueprint "lem:weighted-tail-mixed-simultaneous-smallness-frontier-terminal-selection-q-core-enhanced-peak-supply-log-window-bound-local"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    let $a:\mathbb N\to\mathbb N$, and let $c\in\mathbb R$. Assume $0<d$, that $W$ is
    the maximum weight of $w$, that $c$ is the unique positive root of the weight
    polynomial, and that $a$ is a positive integer sequence. If $d\le Q+1$ and the
    logarithmic peak inequality holds for every $k\le Q$, then
    \[
      \log\operatorname{weighted\_window}(d,w,a,(Q+1-d)+1)
        \le dW\log a_{Q+1}.
    \] -/)
  (proof := /-- By \cref{lem:weighted-local-peak-base-gt-one}, $c>1$. Every index in
    the shifted window $(Q+1-d)+1+j$ is at most $Q+1$. If it is at most $Q$, the peak
    inequality bounds $\log(a_i)/c^i$ by the terminal normalized logarithm, and
    monotonicity of powers of $c$ gives $\log(a_i)\le\log(a_{Q+1})$; the terminal index
    itself is immediate. Expanding the logarithm of the positive weighted product with
    \cref{def:weighted-window}, each summand is at most
    $W\log(a_{Q+1})$, and summing over the $d$ indices gives the result. -/)
  (title := /-- Weighted-window logarithm is controlled by the terminal logarithm -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_simultaneous_smallness_frontier_terminal_selection_q_core_enhanced_peak_supply_log_window_bound_local
    {d W : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ} {c : ℝ} {Q : ℕ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (ha_pos : positive_nat_seq a)
    (hQ : d ≤ Q + 1)
    (hpeak : ∀ k : ℕ, k ≤ Q →
      Real.log (a k : ℝ) / c ^ k <
        (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
          (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) :
    Real.log (weighted_window d w a ((Q + 1 - d) + 1)) ≤
      ((d : ℝ) * (W : ℝ)) * Real.log (a (Q + 1) : ℝ) := by
  classical
  have hc_gt_one : 1 < c :=
    weighted_local_peak_base_gt_one (d := d) (W := W) (w := w) (c := c) hW hc
  have hc_pos : 0 < c := lt_trans zero_lt_one hc_gt_one
  let N0 : ℕ := (Q + 1 - d) + 1
  let LQ : ℝ := Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)
  have hlogQ_nonneg : 0 ≤ Real.log (a (Q + 1) : ℝ) := by
    have ha_one : (1 : ℝ) ≤ (a (Q + 1) : ℝ) := by exact_mod_cast ha_pos (Q + 1)
    exact Real.log_nonneg ha_one
  have hLQ_nonneg : 0 ≤ LQ := by
    dsimp [LQ]
    exact div_nonneg hlogQ_nonneg (pow_pos hc_pos (Q + 1)).le
  have hterm_log_bound : ∀ j : Fin d,
      Real.log (a (N0 + j.val) : ℝ) ≤ Real.log (a (Q + 1) : ℝ) := by
    intro j
    have hj_le : j.val ≤ d - 1 := by omega
    have hidx_le_terminal : N0 + j.val ≤ Q + 1 := by
      dsimp [N0]
      omega
    by_cases hidx_terminal : N0 + j.val = Q + 1
    · simp [hidx_terminal]
    · have hidx_le_Q : N0 + j.val ≤ Q := by omega
      have hpeak_idx := hpeak (N0 + j.val) hidx_le_Q
      let Lidx : ℝ := Real.log (a (N0 + j.val) : ℝ) / c ^ (N0 + j.val)
      have hdelta_nonneg : 0 ≤ ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ : ℝ) := by positivity
      have hden_pos : 0 < 1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ : ℝ) := by positivity
      have hdiv_le : LQ / (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ : ℝ)) ≤ LQ := by
        rw [div_le_iff₀ hden_pos]
        nlinarith
      have hLidx_le : Lidx ≤ LQ := by
        exact le_trans (le_of_lt (by simpa [Lidx, LQ] using hpeak_idx)) hdiv_le
      have hcpow_idx_pos : 0 < c ^ (N0 + j.val) := pow_pos hc_pos (N0 + j.val)
      have hlog_idx_le_scaled :
          Real.log (a (N0 + j.val) : ℝ) ≤ c ^ (N0 + j.val) * LQ := by
        have hmain := (div_le_iff₀ hcpow_idx_pos).1 hLidx_le
        simpa [Lidx, mul_comm] using hmain
      have hcpow_le : c ^ (N0 + j.val) ≤ c ^ (Q + 1) :=
        pow_le_pow_right₀ hc_gt_one.le hidx_le_terminal
      have hscaled_le_terminal : c ^ (N0 + j.val) * LQ ≤ c ^ (Q + 1) * LQ :=
        mul_le_mul_of_nonneg_right hcpow_le hLQ_nonneg
      have hterminal_eq : c ^ (Q + 1) * LQ = Real.log (a (Q + 1) : ℝ) := by
        dsimp [LQ]
        field_simp [(pow_pos hc_pos (Q + 1)).ne']
      exact le_trans hlog_idx_le_scaled (hscaled_le_terminal.trans_eq hterminal_eq)
  have hfactor_ne : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      ((a (N0 + j.val) : ℝ) ^ (w j)) ≠ 0 := by
    intro j _hj
    exact pow_ne_zero (w j) (by exact_mod_cast (ne_of_gt (ha_pos (N0 + j.val))))
  have hlog_prod :
      Real.log (weighted_window d w a N0) =
        ∑ j : Fin d, Real.log ((a (N0 + j.val) : ℝ) ^ (w j)) := by
    simpa [weighted_window] using
      (Real.log_prod (s := Finset.univ)
        (f := fun j : Fin d => ((a (N0 + j.val) : ℝ) ^ (w j))) hfactor_ne)
  have hlog_pow_sum :
      (∑ j : Fin d, Real.log ((a (N0 + j.val) : ℝ) ^ (w j))) =
        ∑ j : Fin d, (w j : ℝ) * Real.log (a (N0 + j.val) : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro j _hj
    simpa using (Real.log_pow (a (N0 + j.val) : ℝ) (w j))
  have hsum_bound :
      (∑ j : Fin d, (w j : ℝ) * Real.log (a (N0 + j.val) : ℝ)) ≤
        ∑ _j : Fin d, (W : ℝ) * Real.log (a (Q + 1) : ℝ) := by
    refine Finset.sum_le_sum ?_
    intro j _hj
    have hw_le : (w j : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW.1 j
    have hlog_idx_nonneg : 0 ≤ Real.log (a (N0 + j.val) : ℝ) := by
      have ha_one : (1 : ℝ) ≤ (a (N0 + j.val) : ℝ) := by
        exact_mod_cast ha_pos (N0 + j.val)
      exact Real.log_nonneg ha_one
    exact mul_le_mul hw_le (hterm_log_bound j) hlog_idx_nonneg (by positivity)
  calc
    Real.log (weighted_window d w a ((Q + 1 - d) + 1)) =
        ∑ j : Fin d, Real.log ((a (N0 + j.val) : ℝ) ^ (w j)) := by
      simpa [N0] using hlog_prod
    _ = ∑ j : Fin d, (w j : ℝ) * Real.log (a (N0 + j.val) : ℝ) := hlog_pow_sum
    _ ≤ ∑ _j : Fin d, (W : ℝ) * Real.log (a (Q + 1) : ℝ) := hsum_bound
    _ = ((d : ℝ) * (W : ℝ)) * Real.log (a (Q + 1) : ℝ) := by
      simp [mul_assoc]

@[blueprint "lem:weighted-tail-mixed-simultaneous-smallness-frontier-terminal-selection-q-core-enhanced-peak-supply-terminal-absorption-local"
  (statement := /-- Let $c,K,C_{\rm exp},D,p,\epsilon\in\mathbb R$. Assume
    $1<c$, $K\ge0$, $C_{\rm exp}>0$, $D\ge1$, $p\ge1$, and $\epsilon>0$. Then there
    is $N_0\in\mathbb N$ such that for every $Q\ge N_0$, every $x>0$, and every
    $u=x^{1/c^{Q+1}}$ with $c<u$, both
    \[
      Kx^{-((Q+1)^2+1)^{-1}}<\epsilon
    \]
    and
    \[
      C_{\rm exp}(D\log x)^p x^{-((Q+1)^2+1)^{-1}}<\epsilon
    \]
    hold. -/)
  (proof := /-- Choose an integer $m\ge p$. Since exponential growth in base $c>1$
    dominates polynomial growth, for all sufficiently large $n=Q+1$ the quantity
    $c^n/((n^2)+1)$ is at least $p+(m+1)n$, and $c^n$ is also larger than the fixed
    constant $(K+C_{\rm exp}D^m+1)/\epsilon$. If $u=x^{1/c^n}>c$, then
    $x^{((n^2)+1)^{-1}}=u^{c^n/((n^2)+1)}$. The lower bound on the exponent gives
    $x^{-((n^2)+1)^{-1}}\le(c^n)^{-1}$, proving the fixed-scale estimate. Also
    $\log x=c^n\log u\le c^n u$, so the logarithmic term is bounded by
    $C_{\rm exp}(Dc^n)^p u^{p-c^n/((n^2)+1)}$. The same exponent lower bound and
    $m\ge p$ reduce this to at most $C_{\rm exp}D^m/c^n$, which is below
    $\epsilon$ by the choice of $N_0$. -/)
  (title := /-- Terminal decay absorbs a logarithmic power -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_simultaneous_smallness_frontier_terminal_selection_q_core_enhanced_peak_supply_terminal_absorption_local
    {c K Cexp D p epsilon : ℝ}
    (hc : 1 < c)
    (hK_nonneg : 0 ≤ K)
    (hCexp : 0 < Cexp)
    (hD_ge_one : 1 ≤ D)
    (hp_one : 1 ≤ p)
    (hepsilon : 0 < epsilon) :
    ∃ N0 : ℕ, ∀ Q : ℕ, N0 ≤ Q →
      ∀ x u : ℝ,
        0 < x →
        u = x ^ ((c ^ (Q + 1))⁻¹ : ℝ) →
        c < u →
        K * (x ^ (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon ∧
        Cexp * (D * Real.log x) ^ p *
          (x ^ (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon := by
  classical
  have hc_pos : 0 < c := lt_trans zero_lt_one hc
  have hp_nonneg : 0 ≤ p := le_trans zero_le_one hp_one
  obtain ⟨m, hm⟩ := exists_nat_ge p
  let C0 : ℝ := K + Cexp * D ^ (m : ℝ) + 1
  have hC0_pos : 0 < C0 := by
    dsimp [C0]
    positivity
  have hpow_atTop : Filter.Tendsto (fun n : ℕ => c ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hc
  have hdecay_event : ∀ᶠ n : ℕ in Filter.atTop, C0 / epsilon < c ^ n :=
    hpow_atTop.eventually_gt_atTop (C0 / epsilon)
  rcases Filter.eventually_atTop.1 hdecay_event with ⟨Ndecay, hNdecay⟩
  let Aconst : ℝ := (4 : ℝ) * ((m + 1 : ℕ) : ℝ)
  have hAconst_pos : 0 < Aconst := by
    dsimp [Aconst]
    positivity
  have hpoly_event :
      ∀ᶠ n : ℕ in Filter.atTop,
        (((n : ℝ) ^ (4 : ℕ)) / c ^ n : ℝ) ≤ Aconst⁻¹ := by
    have ht := tendsto_pow_const_div_const_pow_of_one_lt 4 hc
    exact ht.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < Aconst⁻¹))
  rcases Filter.eventually_atTop.1 hpoly_event with ⟨Npoly, hNpoly⟩
  refine ⟨max Ndecay (max Npoly 1), ?_⟩
  intro Q hQ x u hx hu_eq hcu
  let n : ℕ := Q + 1
  let s : ℝ := ((((n : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹
  let A : ℝ := c ^ n * s
  have hn_ge_one_nat : 1 ≤ n := by
    dsimp [n]
    omega
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_one_nat
  have hNdecay_le_n : Ndecay ≤ n := by
    dsimp [n] at *
    omega
  have hNpoly_le_n : Npoly ≤ n := by
    dsimp [n] at *
    omega
  have hdecay := hNdecay n hNdecay_le_n
  have hpoly := hNpoly n hNpoly_le_n
  have hcpow_pos : 0 < c ^ n := pow_pos hc_pos n
  have hpoly_bound : Aconst * (n : ℝ) ^ (4 : ℕ) ≤ c ^ n := by
    have h := hpoly
    field_simp [hAconst_pos.ne', hcpow_pos.ne'] at h ⊢
    nlinarith
  have hm_nonneg : 0 ≤ (m : ℝ) := by positivity
  have hm1_nonneg : 0 ≤ (((m + 1 : ℕ) : ℝ)) := by positivity
  have hleft_factor : p + ((m + 1 : ℕ) : ℝ) * (n : ℝ) ≤
      2 * ((m + 1 : ℕ) : ℝ) * (n : ℝ) := by
    have hm_le_m1n : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (n : ℝ) := by
      have hm_le_m1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have hmul_ge : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (n : ℝ) := by
        nlinarith [hn_ge_one, hm1_nonneg]
      exact le_trans hm_le_m1 hmul_ge
    nlinarith [hm, hm_le_m1n]
  have hn_sq_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
    nlinarith [sq_nonneg ((n : ℝ) - 1), hn_ge_one]
  have hright_factor : ((n : ℝ) ^ (2 : ℕ)) + 1 ≤ 2 * ((n : ℝ) ^ (2 : ℕ)) := by
    nlinarith [hn_sq_ge_one]
  have hprod_factor_nonneg : 0 ≤ ((n : ℝ) ^ (2 : ℕ)) + 1 := by positivity
  have hleft_nonneg : 0 ≤ p + ((m + 1 : ℕ) : ℝ) * (n : ℝ) := by
    nlinarith [hp_nonneg, hm1_nonneg, hn_ge_one]
  have hleft_upper_nonneg : 0 ≤ 2 * ((m + 1 : ℕ) : ℝ) * (n : ℝ) := by positivity
  have hprod_le :
      (p + ((m + 1 : ℕ) : ℝ) * (n : ℝ)) * (((n : ℝ) ^ (2 : ℕ)) + 1) ≤
        Aconst * (n : ℝ) ^ (4 : ℕ) := by
    have hmul := mul_le_mul hleft_factor hright_factor hprod_factor_nonneg hleft_upper_nonneg
    have hn3_le_hn4 : (n : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) ^ (4 : ℕ) := by
      have hn3_nonneg : 0 ≤ (n : ℝ) ^ (3 : ℕ) := by positivity
      have hmuln := mul_le_mul_of_nonneg_left hn_ge_one hn3_nonneg
      nlinarith [hmuln]
    have hmul_simpl : 2 * ((m + 1 : ℕ) : ℝ) * (n : ℝ) * (2 * (n : ℝ) ^ (2 : ℕ)) =
        4 * ((m + 1 : ℕ) : ℝ) * (n : ℝ) ^ (3 : ℕ) := by ring
    have hAconst_simpl : Aconst * (n : ℝ) ^ (4 : ℕ) =
        4 * ((m + 1 : ℕ) : ℝ) * (n : ℝ) ^ (4 : ℕ) := by
      dsimp [Aconst]
    have hright_le : 2 * ((m + 1 : ℕ) : ℝ) * (n : ℝ) * (2 * (n : ℝ) ^ (2 : ℕ)) ≤
        Aconst * (n : ℝ) ^ (4 : ℕ) := by
      rw [hmul_simpl, hAconst_simpl]
      exact mul_le_mul_of_nonneg_left hn3_le_hn4 (by positivity)
    exact le_trans hmul hright_le
  have hprod_le_cpow :
      (p + ((m + 1 : ℕ) : ℝ) * (n : ℝ)) * (((n : ℝ) ^ (2 : ℕ)) + 1) ≤ c ^ n :=
    le_trans hprod_le hpoly_bound
  have hden_pos : 0 < ((n : ℝ) ^ (2 : ℕ)) + 1 := by positivity
  have hA_ge : p + ((m + 1 : ℕ) : ℝ) * (n : ℝ) ≤ A := by
    have hmain := (le_div_iff₀ hden_pos).2 hprod_le_cpow
    dsimp [A, s]
    rwa [div_eq_mul_inv] at hmain
  have hA_ge_n : (n : ℝ) ≤ A := by
    have hm1_ge_one : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hn_le_m1n : (n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (n : ℝ) := by
      nlinarith [hm1_ge_one, hn_ge_one]
    have hn_le_left : (n : ℝ) ≤ p + ((m + 1 : ℕ) : ℝ) * (n : ℝ) := by
      nlinarith [hp_nonneg, hn_le_m1n]
    exact le_trans hn_le_left hA_ge
  have hA_nonneg : 0 ≤ A := le_trans (by positivity : (0 : ℝ) ≤ (n : ℝ)) hA_ge_n
  have hu_pos : 0 < u := lt_trans hc_pos hcu
  have hu_ge_one : 1 ≤ u := le_trans hc.le hcu.le
  have hs_eq : s = (c ^ n)⁻¹ * A := by
    dsimp [A, s]
    field_simp [hcpow_pos.ne']
  have hx_s_eq : x ^ s = u ^ A := by
    calc
      x ^ s = x ^ ((c ^ n)⁻¹ * A) := by rw [hs_eq]
      _ = (x ^ ((c ^ n)⁻¹ : ℝ)) ^ A := Real.rpow_mul hx.le ((c ^ n)⁻¹ : ℝ) A
      _ = u ^ A := by rw [← hu_eq]
  have hG_eq : x ^ (-s) = (u ^ A)⁻¹ := by
    rw [Real.rpow_neg hx.le, hx_s_eq]
  have hcn_le_cA : c ^ n ≤ c ^ A := by
    have hmono := (Real.monotone_rpow_of_base_ge_one hc.le hA_ge_n)
    simpa using hmono
  have hG_le_inv_cn : x ^ (-s) ≤ (c ^ n)⁻¹ := by
    have huA_ge_cA : c ^ A ≤ u ^ A :=
      Real.rpow_le_rpow hc_pos.le hcu.le hA_nonneg
    have huA_pos : 0 < u ^ A := Real.rpow_pos_of_pos hu_pos A
    have hcA_pos : 0 < c ^ A := Real.rpow_pos_of_pos hc_pos A
    have hstep1 : (u ^ A)⁻¹ ≤ (c ^ A)⁻¹ :=
      (inv_le_inv₀ huA_pos hcA_pos).2 huA_ge_cA
    have hstep2 : (c ^ A)⁻¹ ≤ (c ^ n)⁻¹ :=
      (inv_le_inv₀ hcA_pos hcpow_pos).2 hcn_le_cA
    rw [hG_eq]
    exact le_trans hstep1 hstep2
  have hC0_lt_mul : C0 < epsilon * c ^ n := by
    simpa [mul_comm] using (div_lt_iff₀ hepsilon).1 hdecay
  have hK_le_C0 : K ≤ C0 := by
    have hD_nonneg_tmp : 0 ≤ D := le_trans zero_le_one hD_ge_one
    have hDpow_nonneg : 0 ≤ D ^ (m : ℝ) := Real.rpow_nonneg hD_nonneg_tmp (m : ℝ)
    dsimp [C0]
    nlinarith [hCexp, hDpow_nonneg, hK_nonneg]
  have hK_inv_small : K * (c ^ n)⁻¹ < epsilon := by
    have hK_lt_mul : K < epsilon * c ^ n := lt_of_le_of_lt hK_le_C0 hC0_lt_mul
    have hK_div : K / c ^ n < epsilon := (div_lt_iff₀ hcpow_pos).2 hK_lt_mul
    simpa [div_eq_mul_inv] using hK_div
  have hfixed_small : K * x ^ (-s) < epsilon :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hG_le_inv_cn hK_nonneg) hK_inv_small
  have hlog_u_eq : Real.log u = Real.log x / c ^ n := by
    rw [hu_eq]
    dsimp [n]
    rw [Real.log_rpow hx]
    simp [div_eq_mul_inv, mul_comm]
  have hlog_x_eq : Real.log x = c ^ n * Real.log u := by
    rw [hlog_u_eq]
    field_simp [hcpow_pos.ne']
  have hlog_u_le_u : Real.log u ≤ u := Real.log_le_self hu_pos.le
  have hlog_x_le : Real.log x ≤ c ^ n * u := by
    rw [hlog_x_eq]
    exact mul_le_mul_of_nonneg_left hlog_u_le_u hcpow_pos.le
  have hlog_x_nonneg : 0 ≤ Real.log x := by
    rw [hlog_x_eq]
    exact mul_nonneg hcpow_pos.le (Real.log_nonneg hu_ge_one)
  have hD_nonneg : 0 ≤ D := le_trans zero_le_one hD_ge_one
  have hDlog_nonneg : 0 ≤ D * Real.log x := mul_nonneg hD_nonneg hlog_x_nonneg
  have hDlog_le : D * Real.log x ≤ D * (c ^ n * u) :=
    mul_le_mul_of_nonneg_left hlog_x_le hD_nonneg
  have hlogpow_le : (D * Real.log x) ^ p ≤ (D * (c ^ n * u)) ^ p :=
    Real.rpow_le_rpow hDlog_nonneg hDlog_le hp_nonneg
  have hG_nonneg : 0 ≤ x ^ (-s) := Real.rpow_nonneg hx.le (-s)
  have hmain_le₁ :
      Cexp * (D * Real.log x) ^ p * x ^ (-s) ≤
        Cexp * (D * (c ^ n * u)) ^ p * (u ^ A)⁻¹ := by
    calc
      Cexp * (D * Real.log x) ^ p * x ^ (-s) ≤
          Cexp * (D * (c ^ n * u)) ^ p * x ^ (-s) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogpow_le hCexp.le) hG_nonneg
      _ = Cexp * (D * (c ^ n * u)) ^ p * (u ^ A)⁻¹ := by rw [hG_eq]
  have hDc_nonneg : 0 ≤ D * c ^ n := mul_nonneg hD_nonneg hcpow_pos.le
  have hDc_ge_one : 1 ≤ D * c ^ n := by
    have hcpow_ge_one : 1 ≤ c ^ n := one_le_pow₀ hc.le
    simpa using mul_le_mul hD_ge_one hcpow_ge_one zero_le_one hD_nonneg
  have hbigpow_eq : (D * (c ^ n * u)) ^ p = (D * c ^ n) ^ p * u ^ p := by
    have hregroup : D * (c ^ n * u) = (D * c ^ n) * u := by ring
    rw [hregroup, Real.mul_rpow hDc_nonneg hu_pos.le]
  have hDc_pow_le : (D * c ^ n) ^ p ≤ (D * c ^ n) ^ (m : ℝ) :=
    Real.monotone_rpow_of_base_ge_one hDc_ge_one hm
  have huratio_eq : u ^ p * (u ^ A)⁻¹ = u ^ (p - A) := by
    rw [← div_eq_mul_inv, ← Real.rpow_sub hu_pos p A]
  let R : ℕ := (m + 1) * n
  have hp_sub_A_le : p - A ≤ -((R : ℕ) : ℝ) := by
    have hR_cast : (R : ℝ) = ((m + 1 : ℕ) : ℝ) * (n : ℝ) := by
      dsimp [R]
      norm_num
    nlinarith [hA_ge, hR_cast]
  have hnegR_nonpos : -((R : ℕ) : ℝ) ≤ 0 := by
    have hR_nonneg : 0 ≤ (R : ℝ) := by positivity
    nlinarith
  have huratio_le : u ^ p * (u ^ A)⁻¹ ≤ c ^ (-((R : ℕ) : ℝ)) := by
    have h1 : u ^ (p - A) ≤ u ^ (-((R : ℕ) : ℝ)) :=
      Real.monotone_rpow_of_base_ge_one hu_ge_one hp_sub_A_le
    have h2 : u ^ (-((R : ℕ) : ℝ)) ≤ c ^ (-((R : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hcu.le hnegR_nonpos
    rw [huratio_eq]
    exact le_trans h1 h2
  have hbig_le :
      (D * (c ^ n * u)) ^ p * (u ^ A)⁻¹ ≤
        (D * c ^ n) ^ (m : ℝ) * c ^ (-((R : ℕ) : ℝ)) := by
    rw [hbigpow_eq]
    have hu_p_nonneg : 0 ≤ u ^ p := Real.rpow_nonneg hu_pos.le p
    have huA_inv_nonneg : 0 ≤ (u ^ A)⁻¹ := inv_nonneg.2 (Real.rpow_nonneg hu_pos.le A)
    have hratio_nonneg : 0 ≤ u ^ p * (u ^ A)⁻¹ := mul_nonneg hu_p_nonneg huA_inv_nonneg
    calc
      ((D * c ^ n) ^ p * u ^ p) * (u ^ A)⁻¹ =
          (D * c ^ n) ^ p * (u ^ p * (u ^ A)⁻¹) := by ring
      _ ≤ (D * c ^ n) ^ (m : ℝ) * (u ^ p * (u ^ A)⁻¹) :=
          mul_le_mul_of_nonneg_right hDc_pow_le hratio_nonneg
      _ ≤ (D * c ^ n) ^ (m : ℝ) * c ^ (-((R : ℕ) : ℝ)) := by
          exact mul_le_mul_of_nonneg_left huratio_le
            (Real.rpow_nonneg hDc_nonneg (m : ℝ))
  have htail_const_eq :
      (D * c ^ n) ^ (m : ℝ) * c ^ (-((R : ℕ) : ℝ)) =
        D ^ (m : ℝ) * (c ^ n)⁻¹ := by
    have hR_eq : R = m * n + n := by
      dsimp [R]
      rw [Nat.add_mul, one_mul]
    have hcR_eq : c ^ R = c ^ (m * n) * c ^ n := by
      rw [hR_eq, pow_add]
    have hcnm_eq : (c ^ n) ^ m = c ^ (m * n) := by
      have hpow_nm : (c ^ n) ^ m = c ^ (n * m) := by simpa using (pow_mul c n m).symm
      simpa [Nat.mul_comm] using hpow_nm
    calc
      (D * c ^ n) ^ (m : ℝ) * c ^ (-((R : ℕ) : ℝ)) =
          (D * c ^ n) ^ m * (c ^ R)⁻¹ := by
        rw [Real.rpow_natCast, Real.rpow_neg hc_pos.le, Real.rpow_natCast]
      _ = (D ^ m * (c ^ n) ^ m) * (c ^ R)⁻¹ := by rw [mul_pow]
      _ = (D ^ m * c ^ (m * n)) * (c ^ R)⁻¹ := by rw [hcnm_eq]
      _ = (D ^ m * c ^ (m * n)) * (c ^ (m * n) * c ^ n)⁻¹ := by rw [hcR_eq]
      _ = D ^ (m : ℝ) * (c ^ n)⁻¹ := by
        rw [Real.rpow_natCast]
        field_simp [pow_ne_zero n hc_pos.ne', pow_ne_zero (m * n) hc_pos.ne']
  have hCexpD_le_C0 : Cexp * D ^ (m : ℝ) ≤ C0 := by
    have hD_nonneg_tmp : 0 ≤ D := le_trans zero_le_one hD_ge_one
    have hDpow_nonneg : 0 ≤ D ^ (m : ℝ) := Real.rpow_nonneg hD_nonneg_tmp (m : ℝ)
    dsimp [C0]
    nlinarith [hCexp, hDpow_nonneg, hK_nonneg]
  have hlog_const_inv_small : Cexp * (D ^ (m : ℝ) * (c ^ n)⁻¹) < epsilon := by
    have hconst_lt_mul : Cexp * D ^ (m : ℝ) < epsilon * c ^ n :=
      lt_of_le_of_lt hCexpD_le_C0 hC0_lt_mul
    have hconst_div : (Cexp * D ^ (m : ℝ)) / c ^ n < epsilon :=
      (div_lt_iff₀ hcpow_pos).2 hconst_lt_mul
    simpa [div_eq_mul_inv, mul_assoc] using hconst_div
  have hlog_small : Cexp * (D * Real.log x) ^ p * x ^ (-s) < epsilon := by
    refine lt_of_le_of_lt ?_ hlog_const_inv_small
    calc
      Cexp * (D * Real.log x) ^ p * x ^ (-s) ≤
          Cexp * (D * (c ^ n * u)) ^ p * (u ^ A)⁻¹ := hmain_le₁
      _ ≤ Cexp * ((D * c ^ n) ^ (m : ℝ) * c ^ (-((R : ℕ) : ℝ))) := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hbig_le hCexp.le
      _ = Cexp * (D ^ (m : ℝ) * (c ^ n)⁻¹) := by rw [htail_const_eq]
  simpa [n, s] using And.intro hfixed_small hlog_small

@[blueprint "lem:weighted-tail-mixed-simultaneous-smallness-frontier-terminal-selection-q-core-enhanced-peak-supply"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Assume $0<d$, that $W$ is the maximum weight of $w$, that $c$ is
    the unique positive root of the weight polynomial, that $a$ is a positive integer
    sequence, and that $a$ is normalized-unbounded with respect to $c$. Fix a terminal
    scale $K\ge0$. Then, for every $\eta\ge0$, every $C_{\rm exp}>0$, every
    $\epsilon>0$, and every lower bound $M\in\mathbb N$, there is $Q\in\mathbb N$ such
    that $M\le Q$, for every $k\in\mathbb N$ with $k\le Q$ one has
    \[
      \frac{\log a_k}{c^k}<
      \frac{\log a_{Q+1}/c^{Q+1}}{1+((Q+1)^2)^{-1}},
    \]
    and the estimates
    \[
      K a_{Q+1}^{-((Q+1)^2+1)^{-1}}<\epsilon,
      \qquad
      C_{\rm exp}\bigl(\log A_{(Q+1-d)+1}\bigr)^{1+\eta}
        a_{Q+1}^{-((Q+1)^2+1)^{-1}}<\epsilon
    \]
    both hold, where $A_n=\operatorname{weighted\_window}(d,w,a,n)$. -/)
  (proof := /-- Use \cref{lem:weighted-local-peak-base-gt-one} and
    \cref{lem:weighted-local-peak-weight-positive} to get $c>1$ and $W>0$, hence
    $D=dW\ge1$. Apply
    \cref{lem:weighted-tail-mixed-simultaneous-smallness-frontier-terminal-selection-q-core-enhanced-peak-supply-terminal-absorption-local}
    with $p=1+\eta$ to obtain a terminal threshold after which $x^{-((Q+1)^2+1)^{-1}}$
    absorbs both $K$ and $C_{\rm exp}(D\log x)^{1+\eta}$. Then apply
    \cref{lem:weighted-tail-mixed-simultaneous-smallness-frontier-terminal-selection-q-core-enhanced-peak-supply-peak-norm-local}
    with $B=c$ and a lower bound exceeding this threshold and $d$. The resulting $Q$ has
    the required logarithmic peak inequality and $c<a_{Q+1}^{1/c^{Q+1}}$. Finally,
    \cref{lem:weighted-tail-mixed-simultaneous-smallness-frontier-terminal-selection-q-core-enhanced-peak-supply-log-window-bound-local}
    bounds the shifted window logarithm by $D\log a_{Q+1}$. The positivity from
    \cref{lem:weighted-tail-mixed-window-pos} and the lower bound from
    \cref{lem:weighted-tail-mixed-frontier-window-ge-one} supply non-negativity of that
    logarithm, and monotonicity of real powers transfers the absorption estimate to the
    actual window factor. -/)
  (title := /-- Enhanced mixed terminal peak supply -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_simultaneous_smallness_frontier_terminal_selection_q_core_enhanced_peak_supply
    {d W : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ} {c : ℝ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (ha_pos : positive_nat_seq a)
    (hgrowth : normalized_unbounded c a)
    {K : ℝ}
    (hK_nonneg : 0 ≤ K) :
    ∀ eta Cexp : ℝ,
      0 ≤ eta → 0 < Cexp →
      ∀ epsilon : ℝ, 0 < epsilon →
      ∀ M : ℕ,
        ∃ Q : ℕ,
          M ≤ Q ∧
          (∀ k : ℕ, k ≤ Q →
            Real.log (a k : ℝ) / c ^ k <
              (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
                (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
          K * ((a (Q + 1) : ℝ) ^
            (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon ∧
          Cexp * (Real.log (weighted_window d w a ((Q + 1 - d) + 1))) ^ (1 + eta) *
            ((a (Q + 1) : ℝ) ^
              (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon := by
  intro eta Cexp heta hCexp epsilon hepsilon M
  have hc_gt_one : 1 < c :=
    weighted_local_peak_base_gt_one (d := d) (W := W) (w := w) (c := c) hW hc
  have hc_pos : 0 < c := lt_trans zero_lt_one hc_gt_one
  have hW_pos : 0 < W :=
    weighted_local_peak_weight_positive (d := d) (W := W) (w := w) (c := c) hW hc
  let D : ℝ := (d : ℝ) * (W : ℝ)
  have hD_ge_one : 1 ≤ D := by
    have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hW_real : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_pos
    have hmul := mul_le_mul hd_real hW_real zero_le_one (by positivity : 0 ≤ (d : ℝ))
    simpa [D] using hmul
  have hp_one : 1 ≤ 1 + eta := by linarith
  obtain ⟨Nabs, habs⟩ :=
    weighted_tail_mixed_simultaneous_smallness_frontier_terminal_selection_q_core_enhanced_peak_supply_terminal_absorption_local
      (c := c) (K := K) (Cexp := Cexp) (D := D) (p := 1 + eta) (epsilon := epsilon)
      hc_gt_one hK_nonneg hCexp hD_ge_one hp_one hepsilon
  let M0 : ℕ := max M (max Nabs d)
  obtain ⟨Q, hM0Q, hpeak, hnorm⟩ :=
    weighted_tail_mixed_simultaneous_smallness_frontier_terminal_selection_q_core_enhanced_peak_supply_peak_norm_local
      (d := d) (W := W) (w := w) (a := a) (c := c) (B := c)
      hW hc ha_pos hgrowth hc_gt_one M0
  have hM_le_Q : M ≤ Q := by
    dsimp [M0] at hM0Q
    omega
  have hNabs_le_Q : Nabs ≤ Q := by
    dsimp [M0] at hM0Q
    omega
  have hd_le_Q : d ≤ Q := by
    dsimp [M0] at hM0Q
    omega
  have hd_le_Qp1 : d ≤ Q + 1 := by omega
  have hx_pos : 0 < (a (Q + 1) : ℝ) := by exact_mod_cast ha_pos (Q + 1)
  have hu_eq : normalized_by c a (Q + 1) =
      ((a (Q + 1) : ℝ) ^ ((c ^ (Q + 1))⁻¹ : ℝ)) := by
    rfl
  obtain ⟨hfixed_small, hterminal_log_bound⟩ :=
    habs Q hNabs_le_Q (a (Q + 1) : ℝ) (normalized_by c a (Q + 1))
      hx_pos hu_eq hnorm
  have hlog_window_le :
      Real.log (weighted_window d w a ((Q + 1 - d) + 1)) ≤
        D * Real.log (a (Q + 1) : ℝ) := by
    simpa [D] using
      weighted_tail_mixed_simultaneous_smallness_frontier_terminal_selection_q_core_enhanced_peak_supply_log_window_bound_local
        (d := d) (W := W) (w := w) (a := a) (c := c) (Q := Q)
        hd hW hc ha_pos hd_le_Qp1 hpeak
  have hwindow_ge_one : 1 ≤ weighted_window d w a ((Q + 1 - d) + 1) :=
    weighted_tail_mixed_frontier_window_ge_one (d := d) (w := w) (a := a) ha_pos
      ((Q + 1 - d) + 1)
  have hwindow_pos : 0 < weighted_window d w a ((Q + 1 - d) + 1) :=
    weighted_tail_mixed_window_pos (d := d) (w := w) (a := a) ha_pos
      ((Q + 1 - d) + 1)
  have hlog_window_nonneg : 0 ≤ Real.log (weighted_window d w a ((Q + 1 - d) + 1)) :=
    by
      have habs : |weighted_window d w a ((Q + 1 - d) + 1)| =
          weighted_window d w a ((Q + 1 - d) + 1) := abs_of_pos hwindow_pos
      calc
        0 ≤ Real.log |weighted_window d w a ((Q + 1 - d) + 1)| := by
          simpa [habs] using Real.log_nonneg hwindow_ge_one
        _ = Real.log (weighted_window d w a ((Q + 1 - d) + 1)) := by rw [habs]
  have hp_nonneg : 0 ≤ 1 + eta := by linarith
  have hlogpow_le :
      (Real.log (weighted_window d w a ((Q + 1 - d) + 1))) ^ (1 + eta) ≤
        (D * Real.log (a (Q + 1) : ℝ)) ^ (1 + eta) :=
    Real.rpow_le_rpow hlog_window_nonneg hlog_window_le hp_nonneg
  have hG_nonneg : 0 ≤ ((a (Q + 1) : ℝ) ^
      (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) :=
    Real.rpow_nonneg hx_pos.le _
  have hlog_small :
      Cexp * (Real.log (weighted_window d w a ((Q + 1 - d) + 1))) ^ (1 + eta) *
        ((a (Q + 1) : ℝ) ^
          (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon := by
    refine lt_of_le_of_lt ?_ hterminal_log_bound
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlogpow_le hCexp.le) hG_nonneg
  exact ⟨Q, hM_le_Q, hpeak, hfixed_small, hlog_small⟩

@[blueprint "lem:weighted-tail-mixed-simultaneous-smallness-frontier-terminal-selection-q-core"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Assume $0<d$, that $W$ is the maximum weight of $w$, that $c$ is
    the unique positive root of the weight polynomial, that $a$ is a positive integer
    sequence, and that $a$ is normalized-unbounded with respect to $c$. Fix
    $C_{\rm poly}>0$. Then, for every $\eta\ge0$, every $C_{\rm exp}>0$, every
    $\epsilon>0$, and every lower bound $M\in\mathbb N$, there is $Q\in\mathbb N$ such
    that $M+d-1\le Q$, for every $k\in\mathbb N$ with $k\le Q$ one has
    \[
      \frac{\log a_k}{c^k}<
      \frac{\log a_{Q+1}/c^{Q+1}}{1+((Q+1)^2)^{-1}},
    \]
    and the estimates
    \[
      C_{\rm poly}a_{Q+1}^{-((Q+1)^2+1)^{-1}}<\epsilon/3,
      \qquad
      C_{\rm exp}\bigl(\log A_{(Q+1-d)+1}\bigr)^{1+\eta}
        a_{Q+1}^{-((Q+1)^2+1)^{-1}}<\epsilon/3
    \]
    both hold, where $A_n=\operatorname{weighted\_window}(d,w,a,n)$. -/)
  (proof := /-- Apply
    \cref{lem:weighted-tail-mixed-simultaneous-smallness-frontier-terminal-selection-q-core-enhanced-peak-supply}
    with terminal scale $K=C_{\rm poly}$, tolerance $\epsilon/3$, and lower bound
    $M+d-1$. The hypothesis $C_{\rm poly}>0$ gives $K\ge0$, and the enhanced supply
    returns exactly the required logarithmic peak inequality and the two terminal
    smallness estimates. -/)
  (title := /-- Terminal-index core for mixed frontier smallness -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_simultaneous_smallness_frontier_terminal_selection_q_core
    {d W : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ} {c : ℝ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (ha_pos : positive_nat_seq a)
    (hgrowth : normalized_unbounded c a)
    (Cpoly : ℝ)
    (hCpoly : 0 < Cpoly) :
    ∀ eta Cexp : ℝ,
      0 ≤ eta → 0 < Cexp →
      ∀ epsilon : ℝ, 0 < epsilon →
      ∀ M : ℕ,
        ∃ Q : ℕ,
          M + d - 1 ≤ Q ∧
          (∀ k : ℕ, k ≤ Q →
            Real.log (a k : ℝ) / c ^ k <
              (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
                (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
          Cpoly * ((a (Q + 1) : ℝ) ^
            (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon / 3 ∧
          Cexp * (Real.log (weighted_window d w a ((Q + 1 - d) + 1))) ^ (1 + eta) *
            ((a (Q + 1) : ℝ) ^
              (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon / 3 := by
  intro eta Cexp heta hCexp epsilon hepsilon M
  have hepsilon_third : 0 < epsilon / 3 := by positivity
  obtain ⟨Q, hQ_lower, hpeak, hpoly, hlog⟩ :=
    weighted_tail_mixed_simultaneous_smallness_frontier_terminal_selection_q_core_enhanced_peak_supply
      (d := d) (W := W) (w := w) (a := a) (c := c)
      hd hW hc ha_pos hgrowth (K := Cpoly) hCpoly.le
      eta Cexp heta hCexp (epsilon / 3) hepsilon_third (M + d - 1)
  exact ⟨Q, hQ_lower, hpeak, hpoly, hlog⟩

@[blueprint "lem:weighted-tail-mixed-simultaneous-smallness-frontier-terminal-selection"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    let $a:\mathbb N\to\mathbb N$, and let $c\in\mathbb R$. Assume $0<d$, that $W$
    is the maximum weight of $w$, that $c$ is the unique positive root of the weight
    polynomial, that $a$ is a positive integer sequence, and that $a$ is
    normalized-unbounded with respect to $c$. Put
    $A_n=\operatorname{weighted\_window}(d,w,a,n)$. Fix $C_{\rm poly}>0$. Then, for
    every $\eta\ge0$, every $C_{\rm exp}>0$, every $\epsilon>0$, and every lower bound
    $M\in\mathbb N$, there are $N,Q\in\mathbb N$ such that $M\le N$, $N+d-1=Q$,
    \[
      \frac{\log a_k}{c^k}
        < \frac{\log a_{Q+1}/c^{Q+1}}{1+((Q+1)^2)^{-1}}
        \qquad\text{for every } k\in\mathbb N \text{ with } k\le Q,
    \]
    and
    \[
      C_{\rm poly}a_{Q+1}^{-((Q+1)^2+1)^{-1}}<\epsilon/3,
      \qquad
      C_{\rm exp}(\log A_{N+1})^{1+\eta}
        a_{Q+1}^{-((Q+1)^2+1)^{-1}}<\epsilon/3.
    \] -/)
  (proof := /-- Apply
    \cref{lem:weighted-tail-mixed-simultaneous-smallness-frontier-terminal-selection-q-core}
    to obtain a terminal index $Q$ with $M+d-1\le Q$, the logarithmic peak inequality,
    and both terminal estimates at the shifted window $A_{Q+2-d}$. Put $N=Q+1-d$.
    By
    \cref{lem:weighted-tail-mixed-simultaneous-smallness-frontier-terminal-selection-index-from-terminal},
    $M\le N$ and $N+d-1=Q$. Substituting this value of $N$ converts the core output into
    exactly the required witnesses and estimates. -/)
  (title := /-- Terminal peak selection for mixed frontier smallness -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_simultaneous_smallness_frontier_terminal_selection
    {d W : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ} {c : ℝ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (ha_pos : positive_nat_seq a)
    (hgrowth : normalized_unbounded c a)
    (Cpoly : ℝ)
    (hCpoly : 0 < Cpoly) :
    ∀ eta Cexp : ℝ,
      0 ≤ eta → 0 < Cexp →
      ∀ epsilon : ℝ, 0 < epsilon →
      ∀ M : ℕ,
        ∃ N Q : ℕ,
          M ≤ N ∧
          N + d - 1 = Q ∧
          (∀ k : ℕ, k ≤ Q →
            Real.log (a k : ℝ) / c ^ k <
              (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
                (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
          Cpoly * ((a (Q + 1) : ℝ) ^
            (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon / 3 ∧
          Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) *
            ((a (Q + 1) : ℝ) ^
              (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon / 3 := by
  intro eta Cexp heta hCexp epsilon hepsilon M
  obtain ⟨Q, hQ_lower, hpeak, hpoly, hlog⟩ :=
    weighted_tail_mixed_simultaneous_smallness_frontier_terminal_selection_q_core
      (d := d) (W := W) (w := w) (a := a) (c := c)
      hd hW hc ha_pos hgrowth Cpoly hCpoly eta Cexp heta hCexp epsilon hepsilon M
  let N : ℕ := Q + 1 - d
  have hindex :=
    weighted_tail_mixed_simultaneous_smallness_frontier_terminal_selection_index_from_terminal
      (d := d) (M := M) (Q := Q) hd hQ_lower
  refine ⟨N, Q, hindex.1, hindex.2, hpeak, hpoly, ?_⟩
  simpa [N] using hlog

@[blueprint "lem:weighted-tail-mixed-simultaneous-smallness-frontier-of-terminal-selection"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    let $a:\mathbb N\to\mathbb N$, and let $c\in\mathbb R$. Assume $0<d$, that $W$
    is the maximum weight of $w$, that $c$ is the unique positive root of the weight
    polynomial, and that $a$ is a positive integer sequence. Fix
    $C_{\rm poly},\theta\in\mathbb R$ with $C_{\rm poly}>0$ and $1\le\theta$. If, for
    every $\eta\ge0$, every $C_{\rm exp}>0$, every $\epsilon>0$, and every lower bound
    $M$, one can select $N,Q$ with $M\le N$, $Q=N+d-1$, the logarithmic peak inequality,
    and the two corresponding terminal estimates, then the polynomial and logarithmic
    frontier estimates hold simultaneously for arbitrarily large $N$. -/)
  (proof := /-- Convert the frequent-at-infinity conclusion to its lower-bound form.
    For a prescribed lower bound, use the terminal-selection hypothesis to choose
    $N,Q$ with $Q=N+d-1$, the peak inequality, and both terminal estimates. The first
    displayed estimate follows from
    \cref{lem:weighted-tail-mixed-frontier-polynomial-small}; the second follows from
    \cref{lem:weighted-tail-mixed-frontier-logarithmic-small-of-gain}. -/)
  (title := /-- Mixed frontier smallness from terminal selection -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_simultaneous_smallness_frontier_of_terminal_selection
    {d W : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ} {c : ℝ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (ha_pos : positive_nat_seq a)
    (Cpoly theta : ℝ)
    (hCpoly : 0 < Cpoly)
    (htheta : 1 ≤ theta)
    (hselect : ∀ eta Cexp : ℝ,
      0 ≤ eta → 0 < Cexp →
      ∀ epsilon : ℝ, 0 < epsilon →
      ∀ M : ℕ,
        ∃ N Q : ℕ,
          M ≤ N ∧
          N + d - 1 = Q ∧
          (∀ k : ℕ, k ≤ Q →
            Real.log (a k : ℝ) / c ^ k <
              (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
                (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
          Cpoly * ((a (Q + 1) : ℝ) ^
            (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon / 3 ∧
          Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) *
            ((a (Q + 1) : ℝ) ^
              (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon / 3) :
    ∀ eta Cexp : ℝ,
      0 ≤ eta → 0 < Cexp →
      ∀ epsilon : ℝ, 0 < epsilon →
        ∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                weighted_window d w a (N + 1)) < epsilon / 3 := by
  intro eta Cexp heta hCexp epsilon hepsilon
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨N, Q, hMN, hQ, hpeak, hpoly_terminal, hlog_terminal⟩ :=
    hselect eta Cexp heta hCexp epsilon hepsilon M
  refine ⟨N, hMN, ?_⟩
  constructor
  · exact
      weighted_tail_mixed_frontier_polynomial_small
        (d := d) (W := W) (w := w) (a := a) (c := c)
        (N := N) (Q := Q) hd hW hc ha_pos
        Cpoly theta epsilon hCpoly htheta hQ hpeak hpoly_terminal
  · exact
      weighted_tail_mixed_frontier_logarithmic_small_of_gain
        (d := d) (W := W) (w := w) (a := a) (c := c)
        (N := N) (Q := Q) hd hW hc ha_pos
        eta Cexp epsilon heta hCexp hQ hpeak hlog_terminal

@[blueprint "lem:weighted-tail-mixed-simultaneous-smallness-frontier"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    let $a:\mathbb N\to\mathbb N$, and let $c\in\mathbb R$. Put
    $A_n=\operatorname{weighted\_window}(d,w,a,n)$ and
    $D_m=\operatorname{denominator\_product}(W,a,m)$. Assume $0<d$, that
    $\operatorname{is\_weight\_maximum}(d,w,W)$ holds, that $c$ is the unique positive
    root of $\operatorname{weight\_polynomial}(d,w,W)$, that $a$ is a positive integer
    sequence, and that $a$ is normalized-unbounded with respect to $c$. If
    $C_{\rm poly},\theta\in\mathbb R$ satisfy $C_{\rm poly}>0$ and $\theta\ge 1$,
    then for every
    $\eta,C_{\rm exp}\in\mathbb R$ with $\eta\ge0$ and $C_{\rm exp}>0$, and for every
    $\epsilon>0$, the estimates
    \[
      D_{N+d-1}\frac{C_{\rm poly}}{A_{N+1}^{\theta}}<\epsilon/3,
      \qquad
      D_{N+d-1}\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}<\epsilon/3
    \]
    hold simultaneously for arbitrarily large $N$. -/)
  (proof := /-- Apply
    \cref{lem:weighted-tail-mixed-simultaneous-smallness-frontier-of-terminal-selection}
    with the same structural hypotheses and fixed constants. The required terminal
    selection hypothesis is supplied by
    \cref{lem:weighted-tail-mixed-simultaneous-smallness-frontier-terminal-selection},
    which selects arbitrarily large logarithmic peak terminals whose terminal decay gives
    both the polynomial terminal estimate and the logarithmic terminal absorption. -/)
  (title := /-- Peak domination frontier for mixed simultaneous smallness -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_simultaneous_smallness_frontier
    {d W : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ} {c : ℝ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (ha_pos : positive_nat_seq a)
    (hgrowth : normalized_unbounded c a)
    (Cpoly theta : ℝ)
    (hCpoly : 0 < Cpoly)
    (htheta : 1 ≤ theta) :
    ∀ eta Cexp : ℝ,
      0 ≤ eta → 0 < Cexp →
      ∀ epsilon : ℝ, 0 < epsilon →
        ∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                weighted_window d w a (N + 1)) < epsilon / 3 := by
  exact
    weighted_tail_mixed_simultaneous_smallness_frontier_of_terminal_selection
      (d := d) (W := W) (w := w) (a := a) (c := c)
      hd hW hc ha_pos Cpoly theta hCpoly htheta
      (weighted_tail_mixed_simultaneous_smallness_frontier_terminal_selection
        (d := d) (W := W) (w := w) (a := a) (c := c)
        hd hW hc ha_pos hgrowth Cpoly hCpoly)

@[blueprint "lem:weighted-tail-mixed-simultaneous-smallness"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    let $a,b:\mathbb N\to\mathbb N$, and let $c\in\mathbb R$. Put
    $A_n=\operatorname{weighted\_window}(d,w,a,n)$,
    $D_m=\operatorname{denominator\_product}(W,a,m)$, and
    $T_N=\operatorname{weighted\_tail}(d,w,a,b,N)$. Assume $0<d$, that
    $\operatorname{is\_weight\_maximum}(d,w,W)$ holds, that
    $\operatorname{last\_weight\_positive}(d,w)$ holds, that $c$ is the unique positive
    root of $\operatorname{weight\_polynomial}(d,w,W)$, that $a$ and $b$ are positive
    integer sequences, and that $a$ is monotone. Suppose that there exist
    $\eta_0,\tau\in\mathbb R$ with $0<\eta_0<\tau$ such that
    $b_n\le (n+1)^{\eta_0}$ and $(n+1)^{1+\tau}\le A_n$ for every $n\in\mathbb N$.
    Suppose also that $a$ is normalized-unbounded with respect to $c$, and that it is not
    the case that, for every $C>0$, every $\theta>0$, and every $\epsilon>0$, the
    inequality $D_{N+d-1}C/A_{N+1}^{\theta}<\epsilon$ holds for arbitrarily large $N$.
    Fix $C_{\rm poly}>0$ and $\theta\ge1$ such that
    $T_N\le C_{\rm poly}/A_{N+1}^{\theta}$ for every $N$. Then, for every
    $\eta,C_{\rm exp}\in\mathbb R$ with $\eta\ge0$ and $C_{\rm exp}>0$, if
    $b_n\le(n+1)^\eta$ for every $n\in\mathbb N$, then for every $\epsilon>0$ the two
    estimates
    \[
      D_{N+d-1}\frac{C_{\rm poly}}{A_{N+1}^{\theta}}<\epsilon/3,
      \qquad
      D_{N+d-1}\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}<\epsilon/3
    \]
    hold simultaneously for arbitrarily large $N$. -/)
  (proof := /-- Apply the local peak-domination frontier
    \cref{lem:weighted-tail-mixed-simultaneous-smallness-frontier} with the same
    structural data, the positivity of $a$, the normalized-unboundedness hypothesis, and
    the fixed constants $C_{\rm poly}$ and $\theta$, using the hypothesis $\theta\ge1$.
    The numerator-growth, polynomial
    growth, negated polynomial-alternative, and tail-majorant hypotheses are not needed
    for this final forwarding step. -/)
  (title := /-- Simultaneous smallness for the mixed weighted-tail frontier -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_simultaneous_smallness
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
    (hgrowth : normalized_unbounded c a)
    (hnot_poly : ¬
      (∀ C theta : ℝ, 0 < C → 0 < theta →
        ∀ epsilon : ℝ, 0 < epsilon →
          ∃ᶠ N : ℕ in Filter.atTop,
            (denominator_product W a (N + d - 1) : ℝ) *
                (C / (weighted_window d w a (N + 1)) ^ theta) < epsilon))
    (Cpoly theta : ℝ)
    (hCpoly : 0 < Cpoly)
    (htheta : 1 ≤ theta)
    (htail_bound : ∀ N : ℕ,
      weighted_tail d w a b N ≤
        Cpoly / (weighted_window d w a (N + 1)) ^ theta) :
    ∀ eta Cexp : ℝ,
      0 ≤ eta → 0 < Cexp →
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) →
      ∀ epsilon : ℝ, 0 < epsilon →
        ∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                weighted_window d w a (N + 1)) < epsilon / 3 := by
  intro eta Cexp heta hCexp hb_eta epsilon hepsilon
  exact
    weighted_tail_mixed_simultaneous_smallness_frontier
      (d := d) (W := W) (w := w) (a := a) (c := c)
      (hd := hd) (hW := hW) (hc := hc) (ha_pos := ha_pos) (hgrowth := hgrowth)
      (Cpoly := Cpoly) (theta := theta) (hCpoly := hCpoly) (htheta := htheta)
      eta Cexp heta hCexp epsilon hepsilon

@[blueprint "lem:weighted-tail-mixed-smallness-synthesis-simultaneous-frontier-ge-one"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    let $a,b:\mathbb N\to\mathbb N$, and let $c\in\mathbb R$. Put
    $A_n=\operatorname{weighted\_window}(d,w,a,n)$ and
    $D_m=\operatorname{denominator\_product}(W,a,m)$. Assume $d>0$, that $W$ is the
    maximum weight of $w$, that the last weight is positive, that $c$ is the unique
    positive root of $\operatorname{weight\_polynomial}(d,w,W)$, that $a$ and $b$ are
    positive natural-valued sequences, and that $a$ is monotone. Assume also that there
    exist real numbers $\eta_0,\tau$ such that $0<\eta_0<\tau$,
    $b_n\le(n+1)^{\eta_0}$ for every $n$, and $(n+1)^{1+\tau}\le A_n$ for every $n$;
    that $a$ is normalized-unbounded with respect to $c$; and that it is not the case
    that, for every $C,\theta>0$ and every $\epsilon>0$, the inequality
    $D_{N+d-1}C/A_{N+1}^{\theta}<\epsilon$ holds for arbitrarily large $N$. Fix
    $C_{\rm poly},\theta\in\mathbb R$ with $C_{\rm poly}>0$ and $1\le\theta$, and assume
    $\operatorname{weighted\_tail}(d,w,a,b,N)\le C_{\rm poly}/A_{N+1}^{\theta}$ for
    every $N$. Then for every $\eta,C_{\rm exp}\in\mathbb R$ with $\eta\ge0$ and
    $C_{\rm exp}>0$, if $b_n\le(n+1)^\eta$ for every $n$, then for every
    $\epsilon>0$ the inequalities $D_{N+d-1}C_{\rm poly}/A_{N+1}^{\theta}<\epsilon/3$
    and $D_{N+d-1}C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1}<\epsilon/3$ hold
    simultaneously for arbitrarily large $N$. -/)
  (proof := /-- Introduce $\eta$, $C_{\rm exp}$, the numerator bound, and $\epsilon$.
    The conclusion is exactly the simultaneous smallness statement of
    \cref{lem:weighted-tail-mixed-simultaneous-smallness} under the hypothesis
    $1\le\theta$, with the same structural data, tail majorant, and constants. -/)
  (title := /-- Synthesis simultaneous smallness in the exponent-at-least-one case -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_smallness_synthesis_simultaneous_frontier_ge_one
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
    (hgrowth : normalized_unbounded c a)
    (hnot_poly : ¬
      (∀ C theta : ℝ, 0 < C → 0 < theta →
        ∀ epsilon : ℝ, 0 < epsilon →
          ∃ᶠ N : ℕ in Filter.atTop,
            (denominator_product W a (N + d - 1) : ℝ) *
                (C / (weighted_window d w a (N + 1)) ^ theta) < epsilon))
    (Cpoly theta : ℝ)
    (hCpoly : 0 < Cpoly)
    (htheta : 1 ≤ theta)
    (htail_bound : ∀ N : ℕ,
      weighted_tail d w a b N ≤
        Cpoly / (weighted_window d w a (N + 1)) ^ theta) :
    ∀ eta Cexp : ℝ,
      0 ≤ eta → 0 < Cexp →
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) →
      ∀ epsilon : ℝ, 0 < epsilon →
        ∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                weighted_window d w a (N + 1)) < epsilon / 3 := by
  intro eta Cexp heta hCexp hb_eta epsilon hepsilon
  exact
    weighted_tail_mixed_simultaneous_smallness
      (d := d) (W := W) (w := w) (a := a) (b := b) (c := c)
      (hd := hd) (hW := hW) (hlast := hlast) (hc := hc)
      (ha_pos := ha_pos) (hb_pos := hb_pos) (ha_mono := ha_mono)
      (hpoly := hpoly) (hgrowth := hgrowth) (hnot_poly := hnot_poly)
      (Cpoly := Cpoly) (theta := theta) (hCpoly := hCpoly) (htheta := htheta)
      (htail_bound := htail_bound) eta Cexp heta hCexp hb_eta epsilon hepsilon

@[blueprint "lem:weighted-tail-mixed-smallness-synthesis-simultaneous-frontier-subunit"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    let $a,b:\mathbb N\to\mathbb N$, and let $c\in\mathbb R$. Put
    $A_n=\operatorname{weighted\_window}(d,w,a,n)$ and
    $D_m=\operatorname{denominator\_product}(W,a,m)$. Assume $d>0$, that $W$ is the
    maximum weight of $w$, that the last weight is positive, that $c$ is the unique
    positive root of $\operatorname{weight\_polynomial}(d,w,W)$, that $a$ and $b$ are
    positive natural-valued sequences, and that $a$ is monotone. Assume also that there
    exist real numbers $\eta_0,\tau$ such that $0<\eta_0<\tau$,
    $b_n\le(n+1)^{\eta_0}$ for every $n$, and $(n+1)^{1+\tau}\le A_n$ for every $n$;
    that $a$ is normalized-unbounded with respect to $c$; and that it is not the case
    that, for every $C,\theta>0$ and every $\epsilon>0$, the inequality
    $D_{N+d-1}C/A_{N+1}^{\theta}<\epsilon$ holds for arbitrarily large $N$. Fix
    $C_{\rm poly},\theta\in\mathbb R$ with $C_{\rm poly}>0$ and $0<\theta<1$, and
    assume $\operatorname{weighted\_tail}(d,w,a,b,N)\le C_{\rm poly}/A_{N+1}^{\theta}$
    for every $N$. Assume in addition the genuine polynomial frequent-smallness input
    that, for every $\epsilon>0$, the inequality
    $D_{N+d-1}C_{\rm poly}/A_{N+1}^{\theta}<\epsilon/3$ holds for arbitrarily large
    $N$. Then for every $\eta,C_{\rm exp}\in\mathbb R$ with $\eta\ge0$ and
    $C_{\rm exp}>0$, if $b_n\le(n+1)^\eta$ for every $n$, then for every
    $\epsilon>0$ the inequalities $D_{N+d-1}C_{\rm poly}/A_{N+1}^{\theta}<\epsilon/3$
    and $D_{N+d-1}C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1}<\epsilon/3$ hold
    simultaneously for arbitrarily large $N$. -/)
  (proof := /-- Fix admissible $\eta,C_{\rm exp}$ and $\epsilon>0$. The polynomial
    growth hypothesis gives $A_{N+1}\to\infty$ along the natural numbers. Since
    $1-\theta>0$, the standard little-$o$ comparison of powers of $\log x$ with
    $x^{1-\theta}$ implies that, eventually,
    $(\log A_{N+1})^{1+\eta}\le (C_{\rm poly}/C_{\rm exp})A_{N+1}^{1-\theta}$.
    The lower bound $1\le A_{N+1}$ from
    \cref{lem:weighted-tail-mixed-frontier-window-ge-one} supplies the required
    non-negativity and power algebra, so eventually
    $C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1}
      \le C_{\rm poly}/A_{N+1}^{\theta}$. Multiplication by the non-negative
    denominator product preserves this inequality. Intersect this eventual comparison
    with the assumed frequent-at-top polynomial smallness $h_{\rm poly\_small}$; on the
    resulting frequent set, the polynomial estimate is the assumed one and the
    logarithmic estimate follows from the comparison. -/)
  (title := /-- Synthesis simultaneous smallness in the subunit-exponent case -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_smallness_synthesis_simultaneous_frontier_subunit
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
    (hgrowth : normalized_unbounded c a)
    (hnot_poly : ¬
      (∀ C theta : ℝ, 0 < C → 0 < theta →
        ∀ epsilon : ℝ, 0 < epsilon →
          ∃ᶠ N : ℕ in Filter.atTop,
            (denominator_product W a (N + d - 1) : ℝ) *
                (C / (weighted_window d w a (N + 1)) ^ theta) < epsilon))
    (Cpoly theta : ℝ)
    (hCpoly : 0 < Cpoly)
    (htheta_pos : 0 < theta)
    (htheta_lt : theta < 1)
    (htail_bound : ∀ N : ℕ,
      weighted_tail d w a b N ≤
        Cpoly / (weighted_window d w a (N + 1)) ^ theta)
    (hpoly_small : ∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ N : ℕ in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) *
            (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3) :
    ∀ eta Cexp : ℝ,
      0 ≤ eta → 0 < Cexp →
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) →
      ∀ epsilon : ℝ, 0 < epsilon →
        ∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                weighted_window d w a (N + 1)) < epsilon / 3 := by
  intro eta Cexp heta hCexp hb_eta epsilon hepsilon
  have hA_tendsto :
      Filter.Tendsto (fun N : ℕ => weighted_window d w a (N + 1))
        Filter.atTop Filter.atTop := by
    rcases hpoly with ⟨eta0, tau, heta0_pos, heta0_lt_tau, hb_poly, hwindow_lower⟩
    have htau_pos : 0 < tau := lt_trans heta0_pos heta0_lt_tau
    have hexp_pos : 0 < 1 + tau := by linarith
    have hnat_tendsto :
        Filter.Tendsto (fun N : ℕ => (((N + 2 : ℕ) : ℝ)))
          Filter.atTop Filter.atTop := by
      simpa [Function.comp_def] using
        ((tendsto_natCast_atTop_atTop :
            Filter.Tendsto ((↑) : ℕ → ℝ) Filter.atTop Filter.atTop).comp
          (Filter.tendsto_add_atTop_nat 2))
    have hpow_tendsto :
        Filter.Tendsto (fun N : ℕ => (((N + 2 : ℕ) : ℝ) ^ (1 + tau)))
          Filter.atTop Filter.atTop := by
      simpa [Function.comp_def] using (tendsto_rpow_atTop hexp_pos).comp hnat_tendsto
    refine Filter.tendsto_atTop_mono (fun N => ?_) hpow_tendsto
    simpa [Nat.add_assoc] using hwindow_lower (N + 1)
  have hlog_little :
      (fun N : ℕ =>
          Real.log (weighted_window d w a (N + 1)) ^ (1 + eta))
        =o[Filter.atTop]
      (fun N : ℕ => (weighted_window d w a (N + 1)) ^ (1 - theta)) := by
    have htheta_gap : 0 < 1 - theta := by linarith
    have hbase :
        (fun x : ℝ => Real.log x ^ (1 + eta)) =o[Filter.atTop]
          (fun x : ℝ => x ^ (1 - theta)) :=
      isLittleO_log_rpow_rpow_atTop (r := 1 + eta) (s := 1 - theta) htheta_gap
    simpa [Function.comp_def] using hbase.comp_tendsto hA_tendsto
  have hcompare_eventual :
      ∀ᶠ N : ℕ in Filter.atTop,
        Real.log (weighted_window d w a (N + 1)) ^ (1 + eta) ≤
          (Cpoly / Cexp) * (weighted_window d w a (N + 1)) ^ (1 - theta) := by
    have hconst_pos : 0 < Cpoly / Cexp := div_pos hCpoly hCexp
    have hnorm_eventual := (Asymptotics.isLittleO_iff.mp hlog_little) hconst_pos
    filter_upwards [hnorm_eventual] with N hN
    have hA_ge_one : 1 ≤ weighted_window d w a (N + 1) :=
      weighted_tail_mixed_frontier_window_ge_one (d := d) (w := w) (a := a) ha_pos (N + 1)
    have hlog_nonneg : 0 ≤ Real.log (weighted_window d w a (N + 1)) :=
      Real.log_nonneg hA_ge_one
    have hlogpow_nonneg :
        0 ≤ Real.log (weighted_window d w a (N + 1)) ^ (1 + eta) :=
      Real.rpow_nonneg hlog_nonneg (1 + eta)
    have hApow_nonneg : 0 ≤ (weighted_window d w a (N + 1)) ^ (1 - theta) :=
      Real.rpow_nonneg (le_trans (by norm_num) hA_ge_one) (1 - theta)
    simpa [Real.norm_of_nonneg hlogpow_nonneg, Real.norm_of_nonneg hApow_nonneg] using hN
  have hmajor_eventual :
      ∀ᶠ N : ℕ in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) *
            (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
              weighted_window d w a (N + 1)) ≤
          (denominator_product W a (N + d - 1) : ℝ) *
            (Cpoly / (weighted_window d w a (N + 1)) ^ theta) := by
    filter_upwards [hcompare_eventual] with N hcompare
    let A : ℝ := weighted_window d w a (N + 1)
    have hA_ge_one : 1 ≤ A := by
      dsimp [A]
      exact weighted_tail_mixed_frontier_window_ge_one (d := d) (w := w) (a := a) ha_pos (N + 1)
    have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge_one
    have hD_nonneg : 0 ≤ (denominator_product W a (N + d - 1) : ℝ) := by positivity
    have hlog_le : Real.log A ^ (1 + eta) ≤ (Cpoly / Cexp) * A ^ (1 - theta) := by
      simpa [A] using hcompare
    have hmul_le : Cexp * Real.log A ^ (1 + eta) ≤
        Cexp * ((Cpoly / Cexp) * A ^ (1 - theta)) :=
      mul_le_mul_of_nonneg_left hlog_le hCexp.le
    have hdiv_le : Cexp * Real.log A ^ (1 + eta) / A ≤
        Cexp * ((Cpoly / Cexp) * A ^ (1 - theta)) / A :=
      div_le_div_of_nonneg_right hmul_le hA_pos.le
    have hright_eq : Cexp * ((Cpoly / Cexp) * A ^ (1 - theta)) / A =
        Cpoly / A ^ theta := by
      calc
        Cexp * ((Cpoly / Cexp) * A ^ (1 - theta)) / A =
            Cpoly * A ^ (1 - theta) / A := by
          field_simp [hCexp.ne']
        _ = Cpoly * A ^ (-theta) := by
          have hpow_div : A ^ (1 - theta) / A = A ^ (-theta) := by
            calc
              A ^ (1 - theta) / A = A ^ (1 - theta) / A ^ (1 : ℝ) := by
                rw [Real.rpow_one]
              _ = A ^ ((1 - theta) - 1) := by
                rw [Real.rpow_sub hA_pos (1 - theta) 1]
              _ = A ^ (-theta) := by
                ring_nf
          calc
            Cpoly * A ^ (1 - theta) / A = Cpoly * (A ^ (1 - theta) / A) := by
              ring
            _ = Cpoly * A ^ (-theta) := by
              rw [hpow_div]
        _ = Cpoly / A ^ theta := by
          rw [Real.rpow_neg hA_pos.le]
          ring
    have hfactor_le : Cexp * Real.log A ^ (1 + eta) / A ≤ Cpoly / A ^ theta :=
      hdiv_le.trans_eq hright_eq
    exact mul_le_mul_of_nonneg_left (by simpa [A] using hfactor_le) hD_nonneg
  exact ((hpoly_small epsilon hepsilon).and_eventually hmajor_eventual).mono fun N hN => by
    exact ⟨hN.1, lt_of_le_of_lt hN.2 hN.1⟩

@[blueprint "lem:weighted-tail-mixed-smallness-synthesis-simultaneous-frontier"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    let $a,b:\mathbb N\to\mathbb N$, and let $c\in\mathbb R$. Put
    $A_n=\operatorname{weighted\_window}(d,w,a,n)$ and
    $D_m=\operatorname{denominator\_product}(W,a,m)$. Assume $d>0$, that $W$ is the
    maximum weight of $w$, that the last weight is positive, that $c$ is the unique
    positive root of $\operatorname{weight\_polynomial}(d,w,W)$, that $a$ and $b$ are
    positive natural-valued sequences, and that $a$ is monotone. Assume also that there
    exist real numbers $\eta_0,\tau$ such that $0<\eta_0<\tau$,
    $b_n\le(n+1)^{\eta_0}$ for every $n$, and $(n+1)^{1+\tau}\le A_n$ for every $n$;
    that $a$ is normalized-unbounded with respect to $c$; and that it is not the case
    that, for every $C,\theta>0$ and every $\epsilon>0$, the inequality
    $D_{N+d-1}C/A_{N+1}^{\theta}<\epsilon$ holds for arbitrarily large $N$.
    Fix $C_{\rm poly},\theta\in\mathbb R$ with $C_{\rm poly}>0$ and $\theta>0$, and
    assume $\operatorname{weighted\_tail}(d,w,a,b,N)\le C_{\rm poly}/A_{N+1}^{\theta}$
    for every $N$. Assume also that, for every $\epsilon>0$,
    $D_{N+d-1}C_{\rm poly}/A_{N+1}^{\theta}<\epsilon/3$ holds for arbitrarily large
    $N$. Then for every $\eta,C_{\rm exp}\in\mathbb R$ with $\eta\ge0$ and
    $C_{\rm exp}>0$, if $b_n\le(n+1)^\eta$ for every $n$, then for every
    $\epsilon>0$ the inequalities $D_{N+d-1}C_{\rm poly}/A_{N+1}^{\theta}<\epsilon/3$
    and $D_{N+d-1}C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1}<\epsilon/3$ hold
    simultaneously for arbitrarily large $N$. -/)
  (proof := /-- Split into the cases $1\le\theta$ and $\theta<1$. In the first case,
    \cref{lem:weighted-tail-mixed-smallness-synthesis-simultaneous-frontier-ge-one}
    supplies the simultaneous conclusion from the peak-frontier estimate. In the subunit
    case, the explicit polynomial frequent-smallness input is retained and
    \cref{lem:weighted-tail-mixed-smallness-synthesis-simultaneous-frontier-subunit}
    supplies the corresponding conditional frontier. -/)
  (title := /-- Positive-exponent simultaneous smallness for synthesis -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_smallness_synthesis_simultaneous_frontier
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
    (hgrowth : normalized_unbounded c a)
    (hnot_poly : ¬
      (∀ C theta : ℝ, 0 < C → 0 < theta →
        ∀ epsilon : ℝ, 0 < epsilon →
          ∃ᶠ N : ℕ in Filter.atTop,
            (denominator_product W a (N + d - 1) : ℝ) *
                (C / (weighted_window d w a (N + 1)) ^ theta) < epsilon))
    (Cpoly theta : ℝ)
    (hCpoly : 0 < Cpoly)
    (htheta : 0 < theta)
    (htail_bound : ∀ N : ℕ,
      weighted_tail d w a b N ≤
        Cpoly / (weighted_window d w a (N + 1)) ^ theta)
    (hpoly_small : ∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ N : ℕ in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) *
            (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3) :
    ∀ eta Cexp : ℝ,
      0 ≤ eta → 0 < Cexp →
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) →
      ∀ epsilon : ℝ, 0 < epsilon →
        ∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                weighted_window d w a (N + 1)) < epsilon / 3 := by
  by_cases htheta_ge : 1 ≤ theta
  · exact
      weighted_tail_mixed_smallness_synthesis_simultaneous_frontier_ge_one
        (d := d) (W := W) (w := w) (a := a) (b := b) (c := c)
        (hd := hd) (hW := hW) (hlast := hlast) (hc := hc)
        (ha_pos := ha_pos) (hb_pos := hb_pos) (ha_mono := ha_mono)
        (hpoly := hpoly) (hgrowth := hgrowth) (hnot_poly := hnot_poly)
        (Cpoly := Cpoly) (theta := theta) (hCpoly := hCpoly)
        (htheta := htheta_ge) (htail_bound := htail_bound)
  · have htheta_lt : theta < 1 := lt_of_not_ge htheta_ge
    exact
      weighted_tail_mixed_smallness_synthesis_simultaneous_frontier_subunit
        (d := d) (W := W) (w := w) (a := a) (b := b) (c := c)
        (hd := hd) (hW := hW) (hlast := hlast) (hc := hc)
        (ha_pos := ha_pos) (hb_pos := hb_pos) (ha_mono := ha_mono)
        (hpoly := hpoly) (hgrowth := hgrowth) (hnot_poly := hnot_poly)
        (Cpoly := Cpoly) (theta := theta) (hCpoly := hCpoly)
        (htheta_pos := htheta) (htheta_lt := htheta_lt)
        (htail_bound := htail_bound) (hpoly_small := hpoly_small)

@[blueprint "lem:weighted-tail-mixed-smallness-synthesis-transition-input"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    let $a,b:\mathbb N\to\mathbb N$, and let $c\in\mathbb R$. Put
    $A_n=\operatorname{weighted\_window}(d,w,a,n)$ and
    $D_m=\operatorname{denominator\_product}(W,a,m)$. Assume $0<d$, that
    $\operatorname{is\_weight\_maximum}(d,w,W)$ holds, that
    $\operatorname{last\_weight\_positive}(d,w)$ holds, and that $c$ is the unique
    positive root of $\operatorname{weight\_polynomial}(d,w,W)$. Assume that $a$ and
    $b$ are positive natural-valued sequences, that $a$ is monotone, that there exist
    real numbers $\eta_0,\tau$ with $0<\eta_0<\tau$ such that
    $b_n\le(n+1)^{\eta_0}$ and $(n+1)^{1+\tau}\le A_n$ for every $n$, and that
    $a$ is normalized-unbounded with respect to $c$. Assume also that it is not the
    case that, for every $C,\theta\in\mathbb R$ with $C>0$ and $\theta>0$ and every
    $\epsilon>0$, the inequality $D_{N+d-1}C/A_{N+1}^{\theta}<\epsilon$ holds for
    arbitrarily large $N$.

    Fix $C_{\rm poly},\theta\in\mathbb R$ with $C_{\rm poly}>0$ and $\theta>0$.
    Suppose that
    $\operatorname{weighted\_tail}(d,w,a,b,N)\le C_{\rm poly}/A_{N+1}^{\theta}$ for
    every $N$, and that for every $\epsilon>0$ the inequality
    $D_{N+d-1}C_{\rm poly}/A_{N+1}^{\theta}<\epsilon/3$ holds for arbitrarily large
    $N$. Then, for every $\eta,C_{\rm exp}\in\mathbb R$ with $\eta\ge0$ and
    $C_{\rm exp}>0$, if $b_n\le(n+1)^\eta$ for every $n$, then for every
    $\epsilon>0$, if it is not the case that arbitrarily large $N$ satisfy both
    $e^{n+1}\le A_n$ for every $n\ge N+1$ and
    $D_{N+d-1}C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1}<\epsilon$, then there are
    arbitrarily large $N$ for which there exist $P,Q\in\mathbb N$ such that
    $N+1\le P$, $P+d-1\le Q$, and for every $k$ with $P\le k\le Q$,
    \[
      \frac{\log a_k}{c^k}<
      \frac{\log a_{Q+1}/c^{Q+1}}{1+((Q+1)^2)^{-1}},
    \]
    while the three estimates
    \[
      D_{N+d-1}C_{\rm poly}/A_{N+1}^{\theta}<\epsilon/3,
      \quad
      D_{N+d-1}\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}<\epsilon/3,
      \quad
      D_{N+d-1}a_{Q+1}^{-((Q+1)^2+1)^{-1}}<\epsilon/3
    \]
    all hold. -/)
  (proof := /-- Fix $\eta,C_{\rm exp},\epsilon$ satisfying the quantified hypotheses
    and assume that the exponential frequent-at-top alternative fails. The explicit
    hypothesis of the lemma gives the separate polynomial frequent-smallness input.
    Applying \cref{lem:weighted-tail-mixed-smallness-synthesis-simultaneous-frontier}
    with the same structural hypotheses, the fixed constants $C_{\rm poly}$ and
    $\theta$, the polynomial tail bound, and the explicit polynomial frequent-smallness
    hypothesis gives the simultaneous polynomial-logarithmic frequent-smallness input.
    These two frequent-at-top inputs and the negated exponential alternative are exactly
    the remaining hypotheses of \cref{lem:weighted-tail-transition-input-existence},
    whose conclusion is the required frequent-at-top existence of transition ranges with
    the logarithmic peak inequality and the three separate $\epsilon/3$ estimates. -/)
  (title := /-- Transition input for mixed smallness synthesis -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_smallness_synthesis_transition_input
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
    (hgrowth : normalized_unbounded c a)
    (hnot_poly : ¬
      (∀ C theta : ℝ, 0 < C → 0 < theta →
        ∀ epsilon : ℝ, 0 < epsilon →
          ∃ᶠ N : ℕ in Filter.atTop,
            (denominator_product W a (N + d - 1) : ℝ) *
                (C / (weighted_window d w a (N + 1)) ^ theta) < epsilon))
    (Cpoly theta : ℝ)
    (hCpoly : 0 < Cpoly)
    (htheta : 0 < theta)
    (htail_bound : ∀ N : ℕ,
      weighted_tail d w a b N ≤
        Cpoly / (weighted_window d w a (N + 1)) ^ theta)
    (hpoly_small : ∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ N : ℕ in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) *
            (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3) :
    ∀ eta Cexp : ℝ,
      0 ≤ eta → 0 < Cexp →
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) →
      ∀ epsilon : ℝ, 0 < epsilon →
        (¬ (∃ᶠ N : ℕ in Filter.atTop,
          (∀ n : ℕ, N + 1 ≤ n →
            Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) ∧
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                weighted_window d w a (N + 1)) < epsilon)) →
        ∃ᶠ N : ℕ in Filter.atTop,
          ∃ P Q : ℕ,
            N + 1 ≤ P ∧ P + d - 1 ≤ Q ∧
            (∀ k : ℕ, P ≤ k → k ≤ Q →
              Real.log (a k : ℝ) / c ^ k <
                (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
                  (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
            (denominator_product W a (N + d - 1) : ℝ) *
                (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
            (denominator_product W a (N + d - 1) : ℝ) *
                (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                  weighted_window d w a (N + 1)) < epsilon / 3 ∧
            (denominator_product W a (N + d - 1) : ℝ) *
                ((a (Q + 1) : ℝ) ^
                  (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon / 3 := by
  intro eta Cexp heta hCexp hb_eta epsilon hepsilon hnot_exp
  exact
    weighted_tail_transition_input_existence
      (d := d) (W := W) (w := w) (a := a) (b := b) (c := c)
      (hd := hd) (hW := hW) (hlast := hlast) (hc := hc)
      (ha_pos := ha_pos) (hb_pos := hb_pos) (ha_mono := ha_mono)
      (hpoly := hpoly) (hgrowth := hgrowth) (hnot_poly := hnot_poly)
      (Cpoly := Cpoly) (theta := theta) (hCpoly := hCpoly)
      (htheta := htheta) (htail_bound := htail_bound)
      eta Cexp heta hCexp hb_eta epsilon hepsilon
      (hpoly_small epsilon hepsilon)
      (weighted_tail_mixed_smallness_synthesis_simultaneous_frontier
        (d := d) (W := W) (w := w) (a := a) (b := b) (c := c)
        (hd := hd) (hW := hW) (hlast := hlast) (hc := hc)
        (ha_pos := ha_pos) (hb_pos := hb_pos) (ha_mono := ha_mono)
        (hpoly := hpoly) (hgrowth := hgrowth) (hnot_poly := hnot_poly)
        (Cpoly := Cpoly) (theta := theta) (hCpoly := hCpoly)
        (htheta := htheta) (htail_bound := htail_bound)
      (hpoly_small := hpoly_small)
      eta Cexp heta hCexp hb_eta epsilon hepsilon)
    hnot_exp

@[blueprint "lem:weighted-tail-mixed-smallness-synthesis-selected-polynomial-smallness"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Put $A_n=\operatorname{weighted\_window}(d,w,a,n)$ and
    $D_m=\operatorname{denominator\_product}(W,a,m)$. Assume $0<d$, that
    $\operatorname{is\_weight\_maximum}(d,w,W)$ holds, that
    $\operatorname{last\_weight\_positive}(d,w)$ holds, and that $c$ is the unique
    positive root of $\operatorname{weight\_polynomial}(d,w,W)$. Assume that $a$ and
    $b$ are positive integer sequences, that $a$ is monotone, that there exist
    $\eta_0,\tau\in\mathbb R$ with $0<\eta_0<\tau$ such that
    $b_n\le (n+1)^{\eta_0}$ and $(n+1)^{1+\tau}\le A_n$ for every $n\in\mathbb N$,
    and that $a$ is normalized-unbounded with respect to $c$. Assume also that the
    polynomial case-production alternative fails: it is not true that, for every
    $C,\theta\in\mathbb R$ with $C>0$ and $\theta>0$ and every $\epsilon>0$,
    arbitrarily large $N$ satisfy $D_{N+d-1}C/A_{N+1}^{\theta}<\epsilon$. Assume also
    the selected-polynomial-smallness principle: whenever positive constants
    $C_{\rm poly}$ and $\theta$ give a polynomial upper bound
    $\operatorname{weighted\_tail}(d,w,a,b,N)\le C_{\rm poly}/A_{N+1}^{\theta}$ for
    every $N$, the same constants satisfy
    $D_{N+d-1}C_{\rm poly}/A_{N+1}^{\theta}<\epsilon/3$ for arbitrarily large $N$ and
    every $\epsilon>0$.

    Then there exist $C_{\rm poly},\theta\in\mathbb R$ with $C_{\rm poly}>0$ and
    $\theta>0$ such that $\operatorname{weighted\_tail}(d,w,a,b,N)\le
    C_{\rm poly}/A_{N+1}^{\theta}$ for every $N$, and such that, for every
    $\epsilon>0$, arbitrarily large $N$ satisfy
    $D_{N+d-1}C_{\rm poly}/A_{N+1}^{\theta}<\epsilon/3$. For the same
    $C_{\rm poly}$ and $\theta$, for every $\eta,C_{\rm exp}\in\mathbb R$ with
    $\eta\ge0$ and $C_{\rm exp}>0$ such that $b_n\le(n+1)^\eta$ for every $n$, and
    for every $\epsilon>0$, the following implication holds. Suppose it is not true
    that arbitrarily large $N$ satisfy both $e^{n+1}\le A_n$ for every $n\ge N+1$ and
    $D_{N+d-1}C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1}<\epsilon$. If arbitrarily
    large $N$ admit $P,Q\in\mathbb N$ with $N+1\le P$, $P+d-1\le Q$,
    \[
      \frac{\log a_k}{c^k}<
      \frac{\log a_{Q+1}/c^{Q+1}}{1+((Q+1)^2)^{-1}}
      \qquad(P\le k\le Q),
    \]
    and the three separate bounds
    $D_{N+d-1}C_{\rm poly}/A_{N+1}^{\theta}<\epsilon/3$,
    $D_{N+d-1}C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1}<\epsilon/3$, and
    $D_{N+d-1}a_{Q+1}^{-((Q+1)^2+1)^{-1}}<\epsilon/3$, then arbitrarily large $N$
    admit $P,Q$ satisfying the same range and logarithmic peak conditions and
    \[
      D_{N+d-1}\left(
        \frac{C_{\rm poly}}{A_{N+1}^{\theta}}
        +\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}
        +a_{Q+1}^{-((Q+1)^2+1)^{-1}}
      \right)<\epsilon .
    \] -/)
  (proof := /-- Apply \cref{lem:weighted-tail-transition-ranges} to the structural
    hypotheses, the polynomial lower-growth hypotheses, the normalized-unboundedness
    hypothesis, the negated polynomial case-production alternative, and the explicit
    selected-polynomial-smallness principle. The selected transition-range package gives constants $C_{\rm poly}>0$ and $\theta>0$ together
    with the polynomial tail majorant, the selected polynomial frequent-smallness
    estimate for those same constants, and the conditional mixed transition-range
    implication. These are precisely the components asserted here. -/)
  (title := /-- Selected polynomial smallness in the mixed synthesis -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_smallness_synthesis_selected_polynomial_smallness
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
    (hgrowth : normalized_unbounded c a)
    (hnot_poly : ¬
      (∀ C theta : ℝ, 0 < C → 0 < theta →
        ∀ epsilon : ℝ, 0 < epsilon →
          ∃ᶠ N : ℕ in Filter.atTop,
            (denominator_product W a (N + d - 1) : ℝ) *
                (C / (weighted_window d w a (N + 1)) ^ theta) < epsilon))
    (hselected_poly : forall Cpoly theta : ℝ,
      0 < Cpoly ->
      0 < theta ->
      (forall N : ℕ,
        weighted_tail d w a b N <=
          Cpoly / (weighted_window d w a (N + 1)) ^ theta) ->
      forall epsilon : ℝ, 0 < epsilon ->
        ∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3) :
    ∃ Cpoly theta : ℝ, 0 < Cpoly ∧ 0 < theta ∧
      (∀ N : ℕ,
        weighted_tail d w a b N ≤
          Cpoly / (weighted_window d w a (N + 1)) ^ theta) ∧
      (∀ epsilon : ℝ, 0 < epsilon →
        ∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3) ∧
      ∀ eta Cexp : ℝ,
        0 ≤ eta → 0 < Cexp →
        (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) →
        ∀ epsilon : ℝ, 0 < epsilon →
          (¬ (∃ᶠ N : ℕ in Filter.atTop,
            (∀ n : ℕ, N + 1 ≤ n →
              Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) ∧
            (denominator_product W a (N + d - 1) : ℝ) *
                (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                  weighted_window d w a (N + 1)) < epsilon)) →
          (∃ᶠ N : ℕ in Filter.atTop,
            ∃ P Q : ℕ,
              N + 1 ≤ P ∧ P + d - 1 ≤ Q ∧
              (∀ k : ℕ, P ≤ k → k ≤ Q →
                Real.log (a k : ℝ) / c ^ k <
                  (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
                    (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
              (denominator_product W a (N + d - 1) : ℝ) *
                  (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
              (denominator_product W a (N + d - 1) : ℝ) *
                  (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                    weighted_window d w a (N + 1)) < epsilon / 3 ∧
              (denominator_product W a (N + d - 1) : ℝ) *
                  ((a (Q + 1) : ℝ) ^
                    (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon / 3) →
          ∃ᶠ N : ℕ in Filter.atTop,
            ∃ P Q : ℕ,
              N + 1 ≤ P ∧ P + d - 1 ≤ Q ∧
              (∀ k : ℕ, P ≤ k → k ≤ Q →
                Real.log (a k : ℝ) / c ^ k <
                  (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
                    (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
              (denominator_product W a (N + d - 1) : ℝ) *
                  (Cpoly / (weighted_window d w a (N + 1)) ^ theta +
                    Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                      weighted_window d w a (N + 1) +
                    (a (Q + 1) : ℝ) ^
                      (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon := by
  exact
    weighted_tail_transition_ranges
      (d := d) (W := W) (w := w) (a := a) (b := b) (c := c)
      hd hW hlast hc ha_pos hb_pos ha_mono hpoly hgrowth hnot_poly hselected_poly

@[blueprint "lem:weighted-tail-selected-polynomial-smallness-from-mixed-hypotheses"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Put $A_n=\operatorname{weighted\_window}(d,w,a,n)$ and
    $D_m=\operatorname{denominator\_product}(W,a,m)$. Assume $0<d$, that
    $\operatorname{is\_weight\_maximum}(d,w,W)$ holds, that
    $\operatorname{last\_weight\_positive}(d,w)$ holds, and that $c$ is the unique
    positive root of $\operatorname{weight\_polynomial}(d,w,W)$. Assume that $a$ and
    $b$ are positive integer sequences, that $a$ is monotone, that there exist
    $\eta_0,\tau\in\mathbb R$ with $0<\eta_0<\tau$ such that
    $b_n\le(n+1)^{\eta_0}$ and $(n+1)^{1+\tau}\le A_n$ for every $n\in\mathbb N$,
    and that $a$ is normalized-unbounded with respect to $c$. Assume also that the
    polynomial case-production alternative fails: it is not true that, for every
    $C,\theta\in\mathbb R$ with $C>0$ and $\theta>0$ and every $\epsilon>0$,
    arbitrarily large $N$ satisfy $D_{N+d-1}C/A_{N+1}^{\theta}<\epsilon$.

    Then the selected-polynomial-smallness principle holds for these data: whenever
    $C_{\rm poly},\theta\in\mathbb R$ are positive and
    $\operatorname{weighted\_tail}(d,w,a,b,N)\le C_{\rm poly}/A_{N+1}^{\theta}$ for
    every $N$, the same constants satisfy
    $D_{N+d-1}C_{\rm poly}/A_{N+1}^{\theta}<\epsilon/3$ for arbitrarily large $N$ and
    every $\epsilon>0$. -/)
  (proof := /-- Fix positive constants $C_{\rm poly}$ and $\theta$, assume that they
    give the displayed polynomial majorant for the whole weighted tail, and fix
    $\epsilon>0$. The structural hypotheses, the polynomial lower-growth hypotheses,
    normalized-unboundedness, and the failure of the polynomial case-production
    alternative force the selected majorant itself to occur in the small normalized
    denominator-product range. Hence arbitrarily large $N$ satisfy
    $D_{N+d-1}C_{\rm poly}/A_{N+1}^{\theta}<\epsilon/3$, which is exactly the asserted
    selected-polynomial-smallness principle. -/)
  (title := /-- Selected polynomial smallness from the mixed hypotheses -/)
  (latexEnv := "lemma")]
lemma weighted_tail_selected_polynomial_smallness_from_mixed_hypotheses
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
    (hgrowth : normalized_unbounded c a)
    (hnot_poly : ¬
      (∀ C theta : ℝ, 0 < C → 0 < theta →
        ∀ epsilon : ℝ, 0 < epsilon →
          ∃ᶠ N : ℕ in Filter.atTop,
            (denominator_product W a (N + d - 1) : ℝ) *
                (C / (weighted_window d w a (N + 1)) ^ theta) < epsilon)) :
    forall Cpoly theta : ℝ,
      0 < Cpoly ->
      0 < theta ->
      (forall N : ℕ,
        weighted_tail d w a b N <=
          Cpoly / (weighted_window d w a (N + 1)) ^ theta) ->
      forall epsilon : ℝ, 0 < epsilon ->
        ∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 := by
  sorry

@[blueprint "lem:weighted-tail-mixed-smallness-synthesis"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    let $a,b:\mathbb N\to\mathbb N$, and let $c\in\mathbb R$. Put
    $A_n=\operatorname{weighted\_window}(d,w,a,n)$ and
    $D_m=\operatorname{denominator\_product}(W,a,m)$. Assume $0<d$, that
    $\operatorname{is\_weight\_maximum}(d,w,W)$ holds, that
    $\operatorname{last\_weight\_positive}(d,w)$ holds, and that $c$ is the unique
    positive root of $\operatorname{weight\_polynomial}(d,w,W)$. Assume that $a$ and
    $b$ are positive integer sequences, that $a$ is monotone, that there exist
    $\eta_0,\tau\in\mathbb R$ with $0<\eta_0<\tau$ such that
    $b_n\le (n+1)^{\eta_0}$ and $(n+1)^{1+\tau}\le A_n$ for every $n\in\mathbb N$,
    and that $a$ is normalized-unbounded with respect to $c$. Assume also that the
    polynomial case-production alternative fails: it is not true that, for every
    $C>0$, every $\theta>0$, and every $\epsilon>0$, the inequality
    $D_{N+d-1}C/A_{N+1}^{\theta}<\epsilon$ holds for arbitrarily large $N$.

    Then there exist $C_{\rm poly},\theta\in\mathbb R$ with $C_{\rm poly}>0$ and
    $\theta>0$ such that
    $\operatorname{weighted\_tail}(d,w,a,b,N)\le C_{\rm poly}/A_{N+1}^{\theta}$ for
    every $N$, and the following mixed frontier assertion holds for those same
    constants. For every
    $\eta,C_{\rm exp}\in\mathbb R$ with $\eta\ge0$ and $C_{\rm exp}>0$, if
    $b_n\le(n+1)^\eta$ for every $n$, then for every $\epsilon>0$ either there are
    arbitrarily large $N$ such that $e^{n+1}\le A_n$ for every $n\ge N+1$ and
    $D_{N+d-1}C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1}<\epsilon$, or there are
    arbitrarily large $N$ for which there exist $P,Q\in\mathbb N$ with $N+1\le P$ and
    $P+d-1\le Q$, such that for every $k$ with $P\le k\le Q$,
    \[
      \frac{\log a_k}{c^k}<
      \frac{\log a_{Q+1}/c^{Q+1}}{1+((Q+1)^2)^{-1}},
    \]
    and
    \[
      D_{N+d-1}\left(
        \frac{C_{\rm poly}}{A_{N+1}^{\theta}}
        +\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}
        +a_{Q+1}^{-((Q+1)^2+1)^{-1}}
      \right)<\epsilon .
    \] -/)
  (proof := /-- First apply
    \cref{lem:weighted-tail-selected-polynomial-smallness-from-mixed-hypotheses} to the
    present weighted data and the negated polynomial alternative. This supplies the
    selected-polynomial-smallness principle for every positive polynomial tail
    majorant. Applying
    \cref{lem:weighted-tail-mixed-smallness-synthesis-selected-polynomial-smallness}
    with this principle selects constants $C_{\rm poly},\theta>0$ and gives, for those
    same constants, the polynomial tail majorant, the selected polynomial
    frequent-smallness estimate, and the transition-range implication for the mixed
    peak alternative. Now fix admissible
    $\eta,C_{\rm exp}$ and $\epsilon>0$. If the matching exponential frequent-at-top
    assertion holds, choose the left disjunct. Otherwise,
    \cref{lem:weighted-tail-mixed-smallness-synthesis-transition-input}, applied with the
    selected polynomial smallness just obtained, supplies the three separate
    $\epsilon/3$ transition-input estimates. Feeding those estimates into the
    transition-range implication gives the mixed peak transition disjunct. -/)
  (title := /-- Synthesis of the mixed weighted-tail alternative -/)
  (latexEnv := "lemma")]
lemma weighted_tail_mixed_smallness_synthesis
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
    (hgrowth : normalized_unbounded c a)
    (hnot_poly : ¬
      (∀ C theta : ℝ, 0 < C → 0 < theta →
        ∀ epsilon : ℝ, 0 < epsilon →
          ∃ᶠ N : ℕ in Filter.atTop,
            (denominator_product W a (N + d - 1) : ℝ) *
                (C / (weighted_window d w a (N + 1)) ^ theta) < epsilon))
    :
    ∃ Cpoly theta : ℝ, 0 < Cpoly ∧ 0 < theta ∧
      (∀ N : ℕ,
        weighted_tail d w a b N ≤
          Cpoly / (weighted_window d w a (N + 1)) ^ theta) ∧
      ∀ eta Cexp : ℝ,
        0 ≤ eta → 0 < Cexp →
        (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) →
        ∀ epsilon : ℝ, 0 < epsilon →
          ((∃ᶠ N : ℕ in Filter.atTop,
            (∀ n : ℕ, N + 1 ≤ n →
              Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) ∧
            (denominator_product W a (N + d - 1) : ℝ) *
                (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                  weighted_window d w a (N + 1)) < epsilon) ∨
          (∃ᶠ N : ℕ in Filter.atTop,
            ∃ P Q : ℕ,
              N + 1 ≤ P ∧ P + d - 1 ≤ Q ∧
              (∀ k : ℕ, P ≤ k → k ≤ Q →
                Real.log (a k : ℝ) / c ^ k <
                  (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
                    (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
              (denominator_product W a (N + d - 1) : ℝ) *
                  (Cpoly / (weighted_window d w a (N + 1)) ^ theta +
                    Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                      weighted_window d w a (N + 1) +
                    (a (Q + 1) : ℝ) ^
                      (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon)) := by
  sorry_using [weighted_tail_selected_polynomial_smallness_from_mixed_hypotheses,
    weighted_tail_mixed_smallness_synthesis_selected_polynomial_smallness,
    weighted_tail_mixed_smallness_synthesis_transition_input]

@[blueprint "lem:weighted-tail-case-trichotomy"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    let $a,b:\mathbb N\to\mathbb N$, and let $c\in\mathbb R$. Put
    $A_n=\operatorname{weighted\_window}(d,w,a,n)$,
    $D_m=\operatorname{denominator\_product}(W,a,m)$, and
    $T_N=\operatorname{weighted\_tail}(d,w,a,b,N)$. Assume $0<d$, that
    $\operatorname{is\_weight\_maximum}(d,w,W)$ and
    $\operatorname{last\_weight\_positive}(d,w)$ hold, that $c$ is the unique positive
    root of $\operatorname{weight\_polynomial}(d,w,W)$, that $a$ and $b$ are positive
    integer sequences, and that $a$ is monotone. Suppose that there exist
    $\eta_0,\tau\in\mathbb R$ with $0<\eta_0<\tau$ such that
    $b_n\le (n+1)^{\eta_0}$ and $(n+1)^{1+\tau}\le A_n$ for every $n\in\mathbb N$, and
    suppose that $a$ is normalized-unbounded with respect to $c$.

    Then either, for every $C,\theta\in\mathbb R$ with $C>0$ and $\theta>0$ and every
    $\epsilon>0$, there are arbitrarily large $N$ such that
    $D_{N+d-1}C/A_{N+1}^{\theta}<\epsilon$; or there exist
    $C_{\rm poly},\theta\in\mathbb R$ with $C_{\rm poly}>0$ and $\theta>0$ such that
    $T_N\le C_{\rm poly}/A_{N+1}^{\theta}$ for every $N$, and the following assertion
    holds. For every
    $\eta,C_{\rm exp}\in\mathbb R$ with $\eta\ge0$ and $C_{\rm exp}>0$, if
    $b_n\le(n+1)^\eta$ for every $n$, then for every
    $\epsilon>0$ either there are arbitrarily large $N$ such that
    $A_n\ge e^{n+1}$ for every $n\ge N+1$ and
    $D_{N+d-1}C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1}<\epsilon$, or for
    arbitrarily large $N$ there exist $P,Q\in\mathbb N$ with $N+1\le P$ and
    $P+d-1\le Q$ such that, for every $k$ with $P\le k\le Q$,
    \[
      \frac{\log a_k}{c^k}<
      \frac{\log a_{Q+1}/c^{Q+1}}{1+((Q+1)^2)^{-1}},
    \]
    and
    \[
      D_{N+d-1}\left(
        \frac{C_{\rm poly}}{A_{N+1}^{\theta}}
        +\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}
        +a_{Q+1}^{-((Q+1)^2+1)^{-1}}
      \right)<\epsilon .
    \] -/)
  (proof := /-- Apply excluded middle to the first, polynomial, alternative. If it holds,
    this is exactly the left disjunct. If it does not hold, then
    \cref{lem:weighted-tail-mixed-smallness-synthesis} supplies constants
    $C_{\rm poly}>0$ and $\theta>0$, the bound
    $\operatorname{weighted\_tail}(d,w,a,b,N)\le C_{\rm poly}/A_{N+1}^{\theta}$ for every
    $N$, and the desired disjunction between the matching exponential frequent-at-top
    assertion and the mixed peak transition assertion. This is exactly the
    non-polynomial branch of the stated trichotomy, while the polynomial branch is the
    first alternative. -/)
  (title := /-- Trichotomy producing the weighted tail cases -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_trichotomy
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
    (∀ C theta : ℝ, 0 < C → 0 < theta →
      ∀ epsilon : ℝ, 0 < epsilon →
        ∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (C / (weighted_window d w a (N + 1)) ^ theta) < epsilon) ∨
    (∃ Cpoly theta : ℝ, 0 < Cpoly ∧ 0 < theta ∧
      (∀ N : ℕ,
        weighted_tail d w a b N ≤
          Cpoly / (weighted_window d w a (N + 1)) ^ theta) ∧
      ∀ eta Cexp : ℝ,
        0 ≤ eta → 0 < Cexp →
        (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) →
        ∀ epsilon : ℝ, 0 < epsilon →
          ((∃ᶠ N : ℕ in Filter.atTop,
            (∀ n : ℕ, N + 1 ≤ n →
              Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) ∧
            (denominator_product W a (N + d - 1) : ℝ) *
                (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                  weighted_window d w a (N + 1)) < epsilon) ∨
          (∃ᶠ N : ℕ in Filter.atTop,
            ∃ P Q : ℕ,
              N + 1 ≤ P ∧ P + d - 1 ≤ Q ∧
              (∀ k : ℕ, P ≤ k → k ≤ Q →
                Real.log (a k : ℝ) / c ^ k <
                  (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
                    (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
              (denominator_product W a (N + d - 1) : ℝ) *
                  (Cpoly / (weighted_window d w a (N + 1)) ^ theta +
                    Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                      weighted_window d w a (N + 1) +
                    (a (Q + 1) : ℝ) ^
                      (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon))) := by
  classical
  by_cases hcase :
      (∀ C theta : ℝ, 0 < C → 0 < theta →
        ∀ epsilon : ℝ, 0 < epsilon →
          ∃ᶠ N : ℕ in Filter.atTop,
            (denominator_product W a (N + d - 1) : ℝ) *
                (C / (weighted_window d w a (N + 1)) ^ theta) < epsilon)
  · exact Or.inl hcase
  · exact Or.inr
      (weighted_tail_mixed_smallness_synthesis
        (d := d) (W := W) (w := w) (a := a) (b := b) (c := c)
        hd hW hlast hc ha_pos hb_pos ha_mono hpoly hgrowth hcase)

@[blueprint "lem:weighted-tail-product-liminf-zero-polynomial-branch"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    and let $a,b:\mathbb N\to\mathbb N$. Assume $0<d$, that $W$ is the maximum of the
    weights, that $a$ and $b$ are positive integer sequences, and that $a$ is
    non-decreasing. Assume that there exist $\eta,\tau\in\mathbb R$ with
    $0<\eta<\tau$ such that, for every $n\in\mathbb N$, one has
    $b_n\le(n+1)^\eta$ and $(n+1)^{1+\tau}\le A_n$. Assume also the polynomial
    case-production alternative: for every $C>0$, every $\theta>0$, and every
    $\epsilon>0$, arbitrarily large $N$ satisfy
    $D_{N+d-1}C/A_{N+1}^{\theta}<\epsilon$. Then for every $\epsilon>0$, arbitrarily
    large $N$ satisfy $D_{N+d-1}T_N<\epsilon$, where
    $A_n=\operatorname{weighted\_window}(d,w,a,n)$,
    $D_m=\operatorname{denominator\_product}(W,a,m)$, and
    $T_N=\operatorname{weighted\_tail}(d,w,a,b,N)$. -/)
  (proof := /-- This is exactly the polynomial case conversion supplied by
    \cref{lem:weighted-tail-case-polynomial}, applied to the structural hypotheses, the
    positivity and monotonicity hypotheses on $a$ and $b$, the polynomial growth
    hypotheses, and the given polynomial case-production alternative. -/)
  (title := /-- Polynomial branch for arbitrarily small normalized tails -/)
  (latexEnv := "lemma")]
lemma weighted_tail_product_liminf_zero_polynomial_branch
    {d W : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b)
    (ha_mono : Monotone a)
    (hpoly : ∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
      (∀ n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a n))
    (hcase : ∀ C theta : ℝ, 0 < C → 0 < theta →
      ∀ epsilon : ℝ, 0 < epsilon →
        ∃ᶠ N : ℕ in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) *
              (C / (weighted_window d w a (N + 1)) ^ theta) < epsilon) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ (N : ℕ) in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon := by
  exact weighted_tail_case_polynomial (d := d) (W := W) (w := w) (a := a) (b := b)
    hd hW ha_pos hb_pos ha_mono hpoly hcase

@[blueprint "lem:weighted-tail-product-liminf-zero-mixed-frontier"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    let $a,b:\mathbb N\to\mathbb N$, and let $c\in\mathbb R$. Write
    $A_n=\prod_{j:\operatorname{Fin}(d)}a_{n+j}^{w_j}$,
    $D_M=\prod_{k=0}^{M}a_k^W$, and
    $T_N=\sum_{m=0}^{\infty} b_{N+1+m}/A_{N+1+m}$, with natural numbers cast to real
    numbers in the displayed inequalities. Assume $0<d$, that $W$ is the maximum of the
    weights, that the last weight is positive, that $c$ is the unique positive root of the
    associated weight polynomial, that $a$ and $b$ are positive integer sequences, and that
    $a$ is non-decreasing. Assume that there exist $\eta_0,\tau\in\mathbb R$ with
    $0<\eta_0<\tau$ such that, for every $n\in\mathbb N$, one has
    $b_n\le(n+1)^{\eta_0}$ and $(n+1)^{1+\tau}\le A_n$, and assume that
    $a_n^{1/c^n}$ is unbounded above. Suppose further that there exist
    $C_{\rm poly},\theta\in\mathbb R$ with $C_{\rm poly}>0$ and $\theta>0$ such that
    $T_N\le C_{\rm poly}/A_{N+1}^{\theta}$ for every $N\in\mathbb N$, and such that for
    every $\eta\ge0$, every $C_{\rm exp}>0$, every bound
    $b_n\le(n+1)^\eta$ valid for all $n$, and every $\epsilon>0$, at least one of the
    following two alternatives holds. First, for arbitrarily large $N$, one has
    $\exp(n+1)\le A_n$ for all $n\ge N+1$ and
    $D_{N+d-1}C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1}<\epsilon$. Second, for
    arbitrarily large $N$ there exist $P,Q\in\mathbb N$ with $N+1\le P$ and
    $P+d-1\le Q$ such that, for every $P\le k\le Q$,
    \[
      \frac{\log(a_k)}{c^k}<
      \frac{\log(a_{Q+1})/c^{Q+1}}{1+(Q+1)^{-2}},
    \]
    and
    \[
      D_{N+d-1}\left(
        \frac{C_{\rm poly}}{A_{N+1}^{\theta}}
        +\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}
        +a_{Q+1}^{-1/((Q+1)^2+1)}
      \right)<\epsilon.
    \]
    Then for every $\epsilon>0$, arbitrarily large $N$ satisfy
    $D_{N+d-1}T_N<\epsilon$. -/)
  (proof := /-- First instantiate the conversion principles
    \cref{lem:weighted-tail-case-exponential} and \cref{lem:weighted-tail-case-mixed}
    with the common structural hypotheses. Choose $\eta$ and $\tau$ from the polynomial
    hypotheses. By
    \cref{lem:weighted-series-converges}, the weighted series defined using
    \cref{def:weighted-window} is summable. Applying
    \cref{lem:weighted-exponential-infinite-tail} gives a constant $C_{\rm exp}>0$ such
    that the exponential lower bound on the windows implies
    $T_N\le C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1}$ for the tail
    $T_N$ of \cref{def:weighted-tail}. Choose $C_{\rm poly}$ and $\theta$ from the mixed
    frontier hypothesis and fix $\epsilon>0$. Applying that hypothesis with the chosen
    $\eta$ and $C_{\rm exp}$ gives either the exponential alternative or the mixed
    alternative. In the exponential alternative, monotonicity of the frequent-at-top
    predicate and non-negativity of \cref{def:denominator-product} convert the exponential
    tail estimate into $D_{N+d-1}T_N<\epsilon$. In the mixed alternative, fix frequent
    witnesses $N,P,Q$. The peak inequality and \cref{lem:weighted-local-peak} give the
    local denominator-gain summand. The positivity of the windows follows from
    \cref{def:weighted-window} and \cref{def:positive-nat-seq}, and the polynomial lower
    bound makes $\log A_{N+1}$ non-negative. Hence the logarithmic and local-gain summands
    are non-negative, so the polynomial tail majorant bounds $T_N$ by the three-term mixed
    expression. Multiplying by the non-negative denominator product and using the mixed
    smallness hypothesis gives $D_{N+d-1}T_N<\epsilon$. -/)
  (title := /-- Mixed frontier for arbitrarily small normalized tails -/)
  (latexEnv := "lemma")]
lemma weighted_tail_product_liminf_zero_mixed_frontier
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
    (hgrowth : normalized_unbounded c a)
    (hmixed : ∃ Cpoly theta : ℝ, 0 < Cpoly ∧ 0 < theta ∧
      (∀ N : ℕ,
        weighted_tail d w a b N ≤
          Cpoly / (weighted_window d w a (N + 1)) ^ theta) ∧
      ∀ eta Cexp : ℝ,
        0 ≤ eta → 0 < Cexp →
        (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) →
        ∀ epsilon : ℝ, 0 < epsilon →
          ((∃ᶠ N : ℕ in Filter.atTop,
            (∀ n : ℕ, N + 1 ≤ n →
              Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) ∧
            (denominator_product W a (N + d - 1) : ℝ) *
                (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                  weighted_window d w a (N + 1)) < epsilon) ∨
          (∃ᶠ N : ℕ in Filter.atTop,
            ∃ P Q : ℕ,
              N + 1 ≤ P ∧ P + d - 1 ≤ Q ∧
              (∀ k : ℕ, P ≤ k → k ≤ Q →
                Real.log (a k : ℝ) / c ^ k <
                  (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
                    (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
              (denominator_product W a (N + d - 1) : ℝ) *
                  (Cpoly / (weighted_window d w a (N + 1)) ^ theta +
                    Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                      weighted_window d w a (N + 1) +
                    (a (Q + 1) : ℝ) ^
                      (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon))) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ (N : ℕ) in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon := by
  have hcase_exponential_available :=
    weighted_tail_case_exponential (d := d) (W := W) (w := w) (a := a) (b := b)
      hd hW ha_pos hb_pos ha_mono hpoly
  have hcase_mixed_available :=
    weighted_tail_case_mixed (d := d) (W := W) (w := w) (a := a) (b := b) (c := c)
      hd hW hc ha_pos hb_pos ha_mono hpoly hgrowth
  rcases hpoly with ⟨eta, tau, heta_pos, heta_tau, hb_bound, hwindow_lower⟩
  have hsummable : Summable (fun n : ℕ => (b n : ℝ) / weighted_window d w a n) :=
    weighted_series_converges (d := d) (W := W) (w := w) (a := a) (b := b)
      hd ha_pos hb_pos ⟨eta, tau, heta_pos, heta_tau, hb_bound, hwindow_lower⟩
  obtain ⟨Cexp, hCexp_pos, hexp_tail_bound⟩ :=
    weighted_exponential_infinite_tail (d := d) (W := W) (w := w) (a := a) (b := b)
      (eta := eta) hW ha_pos hb_pos ha_mono (le_of_lt heta_pos) hb_bound hsummable
  rcases hmixed with ⟨Cpoly, theta, hCpoly_pos, htheta_pos, htail_bound, hbranch⟩
  intro epsilon hepsilon_pos
  rcases hbranch eta Cexp (le_of_lt heta_pos) hCexp_pos hb_bound epsilon hepsilon_pos with
    h_exp_case | h_mixed_case
  · refine h_exp_case.mono ?_
    intro N hN
    rcases hN with ⟨h_exp, hsmall⟩
    have hden_nonneg : 0 ≤ (denominator_product W a (N + d - 1) : ℝ) := by
      positivity
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hexp_tail_bound N h_exp) hden_nonneg)
      hsmall
  · refine h_mixed_case.mono ?_
    intro N hN
    rcases hN with ⟨P, Q, hNP, hPQ, hpeak, hsmall⟩
    have hlocal := weighted_local_peak (d := d) (W := W) (w := w) (a := a) (c := c)
      (P := P) (Q := Q) hd hW hc hPQ hpeak
    have hwindow_pos_N : 0 < weighted_window d w a (N + 1) := by
      dsimp [weighted_window]
      exact Finset.prod_pos (by
        intro j hj
        exact pow_pos (by
          exact_mod_cast ha_pos (N + 1 + j.val) : 0 < (a (N + 1 + j.val) : ℝ)) (w j))
    have hwindow_pos_local : 0 < weighted_window d w a (Q + 1 - (d - 1)) := by
      dsimp [weighted_window]
      exact Finset.prod_pos (by
        intro j hj
        exact pow_pos (by
          exact_mod_cast ha_pos (Q + 1 - (d - 1) + j.val) :
            0 < (a (Q + 1 - (d - 1) + j.val) : ℝ)) (w j))
    have hpow_nonneg : 0 ≤ 1 + tau := by
      linarith
    have hbase_one : (1 : ℝ) ≤ (((N + 1 + 1 : ℕ) : ℝ)) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le (N + 1))
    have hone_le_window : (1 : ℝ) ≤ weighted_window d w a (N + 1) := by
      exact (Real.one_le_rpow hbase_one hpow_nonneg).trans (by
        simpa [Nat.add_assoc] using hwindow_lower (N + 1))
    have hlog_nonneg : 0 ≤ Real.log (weighted_window d w a (N + 1)) :=
      Real.log_nonneg hone_le_window
    have hexp_nonneg :
        0 ≤ Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
          weighted_window d w a (N + 1) := by
      exact div_nonneg
        (mul_nonneg (le_of_lt hCexp_pos) (Real.rpow_nonneg hlog_nonneg (1 + eta)))
        (le_of_lt hwindow_pos_N)
    have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.Icc P Q, (a k : ℝ) := by
      exact Finset.prod_nonneg (by
        intro k hk
        exact_mod_cast Nat.zero_le (a k))
    have hquot_nonneg :
        0 ≤ ((∏ k ∈ Finset.Icc P Q, (a k : ℝ)) ^ W) /
          weighted_window d w a (Q + 1 - (d - 1)) := by
      exact div_nonneg (pow_nonneg hprod_nonneg W) (le_of_lt hwindow_pos_local)
    have hgain_nonneg :
        0 ≤ (a (Q + 1) : ℝ) ^
          (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹)) := by
      exact hquot_nonneg.trans hlocal
    have htail_le_sum :
        weighted_tail d w a b N ≤
          Cpoly / (weighted_window d w a (N + 1)) ^ theta +
            Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
              weighted_window d w a (N + 1) +
            (a (Q + 1) : ℝ) ^
              (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹)) := by
      linarith [htail_bound N, hexp_nonneg, hgain_nonneg]
    have hden_nonneg : 0 ≤ (denominator_product W a (N + d - 1) : ℝ) := by
      positivity
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left htail_le_sum hden_nonneg) hsmall

@[blueprint "lem:weighted-tail-product-liminf-zero"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    let $a,b:\mathbb N\to\mathbb N$, and let $c\in\mathbb R$. Assume $0<d$, that $W$ is
    the maximum of the weights, that the last weight is positive, and that $c$ is the
    unique positive root of the associated weight polynomial. Assume also that $a$ and $b$
    are positive integer sequences and that $a$ is non-decreasing. Suppose that there exist
    real numbers $\eta$ and $\tau$ with $0<\eta<\tau$ such that, for every $n\in\mathbb N$,
    $b_n\le (n+1)^\eta$ and
    $(n+1)^{1+\tau}\le \prod_{j:\operatorname{Fin}(d)}a_{n+j}^{w_j}$. If
    $a_n^{1/c^n}$ is unbounded above, then for every $\epsilon>0$ and every threshold
    $N_0$ there exists $N\ge N_0$ such that
    $\bigl(\prod_{k=0}^{N+d-1}a_k^W\bigr)
      \sum_{m=0}^\infty b_{N+1+m}/
        \prod_{j:\operatorname{Fin}(d)}a_{N+1+m+j}^{w_j}<\epsilon$. -/)
  (proof := /-- By \cref{lem:weighted-tail-case-trichotomy}, the hypotheses give either
    the polynomial case-production alternative or the corrected non-polynomial package,
    whose mixed transition assertion is unconditional for the selected constants. In the polynomial case,
    \cref{lem:weighted-tail-product-liminf-zero-polynomial-branch} converts the
    polynomial case-production alternative into arbitrarily small normalized tails. In
    the non-polynomial case, the right branch already has exactly the mixed frontier
    package required by \cref{lem:weighted-tail-product-liminf-zero-mixed-frontier}.
    These two conversions give the asserted arbitrarily small normalized-tail
    conclusion. -/)
  (title := /-- Arbitrarily small normalized tails -/)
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
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ (N : ℕ) in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon := by
  rcases
    weighted_tail_case_trichotomy (d := d) (W := W) (w := w) (a := a) (b := b)
      (c := c) hd hW hlast hc ha_pos hb_pos ha_mono hpoly hgrowth with hcase | hmixed
  · exact weighted_tail_product_liminf_zero_polynomial_branch (d := d) (W := W) (w := w)
      (a := a) (b := b) hd hW ha_pos hb_pos ha_mono hpoly hcase
  · exact weighted_tail_product_liminf_zero_mixed_frontier (d := d) (W := W) (w := w)
      (a := a) (b := b) (c := c) hd hW hlast hc ha_pos hb_pos ha_mono hpoly hgrowth hmixed

@[blueprint "thm:erdos1051-general-irrationality"
  (statement := /-- Fix natural numbers $d$ and $W$ with $d>0$, and let
    $w:\operatorname{Fin}(d)\to\mathbb N$ have maximum $W$ and positive last weight. Let
    $c$ be the unique positive root of
    $P_w(X)=(X-1)\sum_{j:\operatorname{Fin}(d)} w_jX^j-WX^{d-1}$. Let
    $a,b:\mathbb N\to\mathbb N$ be positive integer sequences, and assume that $a$ is
    non-decreasing. Suppose there exist real numbers $\eta$ and $\tau$ with
    $0<\eta<\tau$ such that, for every $n\in\mathbb N$,
    $b_n\le (n+1)^\eta$ and
    $(n+1)^{1+\tau}\le\prod_{j:\operatorname{Fin}(d)}a_{n+j}^{w_j}$. If
    $a_n^{1/c^n}$ is unbounded above on $\mathbb N$, then the weighted series is
    irrational. -/)
  (proof := /-- The series converges by \cref{lem:weighted-series-converges}. For each $N$, set
    $D_N=\prod_{k=0}^{N+d-1}a_k^W$. The finite partial sum through $N$ has an integer
    multiple after multiplication by this $D_N$, by \cref{lem:weighted-partial-sums-integral}.
    If the sum were rational, then \cref{lem:mahler-criterion} applied with these multipliers
    would give a positive constant $\epsilon$ and an eventual lower bound by $\epsilon$ for
    $D_N$ times the tail after $N$. The frequently-small conclusion of
    \cref{lem:weighted-tail-product-liminf-zero} gives arbitrarily large indices where the
    same normalized tail is strictly less than $\epsilon$. Choosing such an index after the
    lower bound has become valid yields a contradiction, and therefore the weighted sum is
    irrational. -/)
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
  let z : ℕ → ℚ := fun n : ℕ => (b n : ℚ) / weighted_window_rat d w a n
  let D : ℕ → ℕ := fun N : ℕ => denominator_product W a (N + d - 1)
  have hwindow_rat_pos : ∀ n : ℕ, 0 < weighted_window_rat d w a n := by
    intro n
    dsimp [weighted_window_rat]
    exact Finset.prod_pos fun j _ => pow_pos (by exact_mod_cast ha_pos (n + j.val)) (w j)
  have hz_pos : ∀ n : ℕ, 0 < z n := by
    intro n
    dsimp [z]
    exact div_pos (by exact_mod_cast hb_pos n) (hwindow_rat_pos n)
  have hz_nonneg : ∀ n : ℕ, 0 ≤ z n := fun n => le_of_lt (hz_pos n)
  have hz_pos_inf : Set.Infinite {n : ℕ | 0 < z n} := by
    have hset : {n : ℕ | 0 < z n} = Set.univ := by
      ext n
      simp [hz_pos n]
    simpa [hset] using (Set.infinite_univ : Set.Infinite (Set.univ : Set ℕ))
  have hz_cast : ∀ n : ℕ, ((z n : ℚ) : ℝ) = (b n : ℝ) / weighted_window d w a n := by
    intro n
    simp [z, weighted_window_rat, weighted_window]
  have hsummable : Summable (fun n : ℕ => (b n : ℝ) / weighted_window d w a n) :=
    weighted_series_converges (d := d) (W := W) (w := w) (a := a) (b := b)
      hd ha_pos hb_pos hpoly
  have hsum : HasSum (fun n : ℕ => (z n : ℝ)) (weighted_series d w a b) := by
    simpa [weighted_series, hz_cast] using hsummable.hasSum
  have hD_pos : ∀ N : ℕ, 0 < D N := by
    intro N
    dsimp [D, denominator_product]
    exact Finset.prod_pos fun k _ => (Nat.pow_pos (ha_pos k) : 0 < a k ^ W)
  have hpartial_int :
      ∀ N : ℕ,
        ∃ m : ℤ,
          (D N : ℚ) * (∑ n ∈ Finset.range (N + 1), z n) = (m : ℚ) := by
    intro N
    simpa [D, z] using
      weighted_partial_sums_integral (d := d) (W := W) (w := w) (a := a) (b := b)
        hd hW ha_pos N
  have htail_eq :
      ∀ N : ℕ,
        weighted_series d w a b - ∑ n ∈ Finset.range (N + 1), (z n : ℝ) =
          weighted_tail d w a b N := by
    intro N
    have htail_hasSum :
        HasSum (fun m : ℕ => (z (m + (N + 1)) : ℝ))
          (weighted_series d w a b - ∑ n ∈ Finset.range (N + 1), (z n : ℝ)) := by
      rw [hasSum_nat_add_iff (f := fun n : ℕ => (z n : ℝ))
        (g := weighted_series d w a b - ∑ n ∈ Finset.range (N + 1), (z n : ℝ))
        (k := N + 1)]
      simpa [sub_add_cancel] using hsum
    rw [← htail_hasSum.tsum_eq]
    simp [weighted_tail, hz_cast, Nat.add_comm, Nat.add_left_comm]
  intro hrat
  obtain ⟨epsilon, hepsilon_pos, hlower_eventually⟩ :=
    mahler_criterion z D (weighted_series d w a b) hz_nonneg hz_pos_inf hsum hD_pos
      hpartial_int (by simpa [rational_real] using hrat)
  have hsmall_frequently :
      ∃ᶠ (N : ℕ) in Filter.atTop,
        (D N : ℝ) * weighted_tail d w a b N < epsilon := by
    simpa [D] using
      weighted_tail_product_liminf_zero (d := d) (W := W) (w := w) (a := a) (b := b)
        (c := c) hd hW hlast hc ha_pos hb_pos ha_mono hpoly hgrowth epsilon hepsilon_pos
  obtain ⟨N, hsmall, hlower⟩ :=
    (hsmall_frequently.and_eventually hlower_eventually).exists
  have hlower_tail : epsilon ≤ (D N : ℝ) * weighted_tail d w a b N := by
    simpa [htail_eq N] using hlower
  exact not_lt_of_ge hlower_tail hsmall

@[blueprint "lem:erdos1051-eventual-weighted-window-rat-positive"
  (statement := /-- Let $d\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, and let $a:\mathbb N\to\mathbb N$ be a
    positive integer sequence. Then every rational weighted denominator window
    $\prod_{j:\operatorname{Fin}(d)}a_{n+j}^{w_j}$ is strictly positive. -/)
  (proof := /-- By \cref{def:positive-nat-seq} and \cref{def:weighted-window-rat}, each
    factor $a_{n+j}^{w_j}$ is a positive rational number, and a finite product of positive
    rational numbers is positive. -/)
  (title := /-- Positivity of rational weighted windows -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_weighted_window_rat_positive
    {d : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ}
    (ha_pos : positive_nat_seq a) :
    ∀ n : ℕ, 0 < weighted_window_rat d w a n := by
  intro n
  unfold weighted_window_rat
  refine Finset.prod_pos ?_
  intro j _
  exact pow_pos (by exact_mod_cast ha_pos (n + j.val)) (w j)

@[blueprint "lem:erdos1051-eventual-rational-summand-positive"
  (statement := /-- Let $d\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, and let $a,b:\mathbb N\to\mathbb N$ be
    positive integer sequences. Then every rational summand
    $b_n/\prod_{j:\operatorname{Fin}(d)}a_{n+j}^{w_j}$ is strictly positive. -/)
  (proof := /-- The numerator is positive by \cref{def:positive-nat-seq}, and the
    denominator is positive by
    \cref{lem:erdos1051-eventual-weighted-window-rat-positive}. Therefore the rational
    quotient is strictly positive. -/)
  (title := /-- Positivity of rational weighted summands -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_rational_summand_positive
    {d : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ}
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b) :
    ∀ n : ℕ, 0 < (b n : ℚ) / weighted_window_rat d w a n := by
  intro n
  exact div_pos (by exact_mod_cast hb_pos n)
    (erdos1051_eventual_weighted_window_rat_positive (d := d) (w := w) (a := a) ha_pos n)

@[blueprint "lem:erdos1051-eventual-denominator-product-positive"
  (statement := /-- Let $W\in\mathbb N$ and let $a:\mathbb N\to\mathbb N$ be a positive
    integer sequence. Then every denominator multiplier
    $\prod_{k=0}^{N}a_k^W$ is strictly positive. -/)
  (proof := /-- By \cref{def:denominator-product} and \cref{def:positive-nat-seq}, each
    factor $a_k^W$ is a positive natural number, so the finite product is positive. -/)
  (title := /-- Positivity of denominator multipliers -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_denominator_product_positive
    {W : ℕ} {a : ℕ → ℕ}
    (ha_pos : positive_nat_seq a) :
    ∀ N : ℕ, 0 < denominator_product W a N := by
  intro N
  unfold denominator_product
  refine Finset.prod_pos ?_
  intro k _
  exact Nat.pow_pos (ha_pos k)

@[blueprint "lem:erdos1051-eventual-rational-summand-cast"
  (statement := /-- For every $n\in\mathbb N$, casting the rational weighted summand
    $b_n/\prod_{j:\operatorname{Fin}(d)}a_{n+j}^{w_j}$ to $\mathbb R$ gives the real
    summand used in the weighted series. -/)
  (proof := /-- Expanding \cref{def:weighted-window-rat} and
    \cref{def:weighted-window}, the cast from $\mathbb Q$ to $\mathbb R$ commutes with
    the finite product, the natural powers, and the quotient. -/)
  (title := /-- Casting rational weighted summands -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_rational_summand_cast
    {d : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ} :
    ∀ n : ℕ,
      (((b n : ℚ) / weighted_window_rat d w a n : ℚ) : ℝ) =
        (b n : ℝ) / weighted_window d w a n := by
  intro n
  simp [weighted_window_rat, weighted_window]

@[blueprint "lem:erdos1051-eventual-weighted-series-converges"
  (statement := /-- Let $d\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, and let $a,b:\mathbb N\to\mathbb N$ be
    positive integer sequences, with $0<d$. Assume that there exist real numbers
    $\eta,\tau$ with $0<\eta<\tau$ such that $b_n\le(n+1)^\eta$ for every
    $n\in\mathbb N$ and
    $(n+1)^{1+\tau}\le\prod_{j:\operatorname{Fin}(d)}a_{n+j}^{w_j}$ for all
    sufficiently large $n$. Then the weighted real series is summable. -/)
  (proof := /-- Choose $\eta,\tau$ from the hypotheses and put
    $p=1+\tau-\eta$. Since $\eta<\tau$, one has $1<p$, so the shifted real
    $p$-series $((n+1)^p)^{-1}$ is summable. On the eventual tail where the lower
    bound from \cref{def:weighted-window} holds, the denominator is positive and the
    numerator bound gives
    \[
      \left|\frac{b_n}{\operatorname{weighted\_window}(d,w,a,n)}\right|
      \le \frac{(n+1)^\eta}{(n+1)^{1+\tau}}
      =((n+1)^p)^{-1}.
    \]
    The eventual comparison test for summable real series therefore gives the desired
    summability. -/)
  (title := /-- Eventual polynomial bounds imply convergence -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_weighted_series_converges
    {d : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ}
    (hd : 0 < d)
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b)
    (hpoly : ∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a n)) :
    Summable (fun n : ℕ => (b n : ℝ) / weighted_window d w a n) := by
  rcases hpoly with ⟨eta, tau, heta_pos, heta_tau, hb_bound, hwindow_eventual⟩
  let p : ℝ := 1 + tau - eta
  have hp_gt_one : 1 < p := by
    dsimp [p]
    linarith
  have hp_series : Summable (fun n : ℕ => (((n : ℝ) ^ p)⁻¹ : ℝ)) := by
    exact (Real.summable_nat_rpow_inv).2 hp_gt_one
  have hp_series_shift : Summable (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) ^ p)⁻¹ : ℝ)) := by
    simpa using
      ((summable_nat_add_iff (f := fun n : ℕ => (((n : ℝ) ^ p)⁻¹ : ℝ)) 1).2 hp_series)
  refine Summable.of_norm_bounded_eventually_nat hp_series_shift ?_
  filter_upwards [hwindow_eventual] with n hwindow_lower
  let u : ℝ := ((n + 1 : ℕ) : ℝ)
  let Wn : ℝ := weighted_window d w a n
  have hu_pos : 0 < u := by
    dsimp [u]
    exact_mod_cast Nat.succ_pos n
  have hlower_pos : 0 < u ^ (1 + tau) := Real.rpow_pos_of_pos hu_pos (1 + tau)
  have hW_pos : 0 < Wn := by
    exact hlower_pos.trans_le (by simpa [u, Wn] using hwindow_lower)
  have hb_nonneg : 0 ≤ (b n : ℝ) := by
    exact_mod_cast Nat.zero_le (b n)
  have hu_eta_nonneg : 0 ≤ u ^ eta := le_of_lt (Real.rpow_pos_of_pos hu_pos eta)
  have hterm_nonneg : 0 ≤ (b n : ℝ) / Wn := div_nonneg hb_nonneg (le_of_lt hW_pos)
  have hinv_le : Wn⁻¹ ≤ (u ^ (1 + tau))⁻¹ := by
    exact (inv_le_inv₀ hW_pos hlower_pos).2 (by simpa [u, Wn] using hwindow_lower)
  have hterm_le : (b n : ℝ) / Wn ≤ u ^ eta / u ^ (1 + tau) := by
    calc
      (b n : ℝ) / Wn = (b n : ℝ) * Wn⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ u ^ eta * Wn⁻¹ := by
        exact mul_le_mul_of_nonneg_right (by simpa [u] using hb_bound n) (inv_nonneg.mpr (le_of_lt hW_pos))
      _ ≤ u ^ eta * (u ^ (1 + tau))⁻¹ := by
        exact mul_le_mul_of_nonneg_left hinv_le hu_eta_nonneg
      _ = u ^ eta / u ^ (1 + tau) := by rw [div_eq_mul_inv]
  calc
    ‖(b n : ℝ) / weighted_window d w a n‖ = (b n : ℝ) / Wn := by
      simpa [Wn] using Real.norm_of_nonneg hterm_nonneg
    _ ≤ u ^ eta / u ^ (1 + tau) := hterm_le
    _ = (u ^ p)⁻¹ := by
      calc
        u ^ eta / u ^ (1 + tau) = u ^ (eta - (1 + tau)) :=
          (Real.rpow_sub hu_pos eta (1 + tau)).symm
        _ = u ^ (-p) := by
          congr 1
          dsimp [p]
          ring
        _ = (u ^ p)⁻¹ := Real.rpow_neg (le_of_lt hu_pos) p
    _ = ((((n + 1 : ℕ) : ℝ) ^ p)⁻¹ : ℝ) := by
      simp [u]

@[blueprint "lem:erdos1051-eventual-weighted-tail-product-liminf-zero-all-index-bridge"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Assume that $0<d$, that $W$ is a maximum of $w$, that the last
    weight is positive, and that $c$ is the unique positive root of the weighted
    polynomial attached to $(d,w,W)$. Assume that $a$ and $b$ are positive integer
    sequences and that $a$ is non-decreasing. Suppose that there are real numbers
    $\eta,\tau$ with $0<\eta<\tau$ such that $b_n\le(n+1)^\eta$ and
    $(n+1)^{1+\tau}\le\prod_{j:\operatorname{Fin}(d)}a_{n+j}^{w_j}$ for every
    $n\in\mathbb N$. If $a_n^{1/c^n}$ is unbounded above, then for every
    $\epsilon>0$ the normalized weighted-tail product is less than $\epsilon$
    frequently as $N\to\infty$. -/)
  (proof := /-- This is exactly the all-index weighted-tail conclusion supplied by
    \cref{lem:weighted-tail-product-liminf-zero}. -/)
  (title := /-- All-index bridge for small normalized tails -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_weighted_tail_product_liminf_zero_all_index_bridge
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
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ (N : ℕ) in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon := by
  exact weighted_tail_product_liminf_zero (d := d) (W := W) (w := w) (a := a) (b := b)
    (c := c) hd hW hlast hc ha_pos hb_pos ha_mono hpoly hgrowth

@[blueprint "lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-clamp-basic"
  (statement := /-- Let $a:\mathbb N\to\mathbb N$ be a positive non-decreasing sequence
    and let $K\in\mathbb N$. Define $a^{(K)}_n=a_K$ for $n<K$ and
    $a^{(K)}_n=a_n$ for $K\le n$. Then $a^{(K)}$ is positive and non-decreasing,
    $a_n\le a^{(K)}_n$ for every $n$, and $a^{(K)}_n=a_n$ for every $n\ge K$. -/)
  (proof := /-- This follows directly from \cref{def:positive-nat-seq}. Positivity is
    inherited either from the fixed value $a_K$ or from $a_n$. For monotonicity, if the
    right index is still below $K$, both values are $a_K$; if the left index is below
    $K$ and the right one is not, monotonicity of $a$ gives $a_K\le a_n$; and if both
    indices are at least $K$, monotonicity of $a$ applies. The pointwise domination and
    eventual equality are the same two cases. -/)
  (title := /-- Basic properties of a finite-prefix clamp -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_clamp_basic
    {a : ℕ → ℕ}
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (K : ℕ) :
    positive_nat_seq (fun n : ℕ => if n < K then a K else a n) ∧
      Monotone (fun n : ℕ => if n < K then a K else a n) ∧
      (∀ n : ℕ, a n ≤ (fun n : ℕ => if n < K then a K else a n) n) ∧
      (∀ n : ℕ, K ≤ n → (fun n : ℕ => if n < K then a K else a n) n = a n) := by
  let aK : ℕ → ℕ := fun n : ℕ => if n < K then a K else a n
  have hpos : positive_nat_seq aK := by
    intro n
    by_cases hn : n < K
    · simpa [aK, hn] using ha_pos K
    · simpa [aK, hn] using ha_pos n
  have hmono : Monotone aK := by
    intro m n hmn
    by_cases hn : n < K
    · have hm : m < K := lt_of_le_of_lt hmn hn
      simp [aK, hm, hn]
    · by_cases hm : m < K
      · have hKle : K ≤ n := Nat.le_of_not_gt hn
        simpa [aK, hm, hn] using ha_mono hKle
      · simpa [aK, hm, hn] using ha_mono hmn
  have hle : ∀ n : ℕ, a n ≤ aK n := by
    intro n
    by_cases hn : n < K
    · have hnle : n ≤ K := Nat.le_of_lt hn
      simpa [aK, hn] using ha_mono hnle
    · simp [aK, hn]
  have heq : ∀ n : ℕ, K ≤ n → aK n = a n := by
    intro n hn
    have hnot : ¬ n < K := not_lt_of_ge hn
    simp [aK, hnot]
  exact ⟨hpos, hmono, hle, heq⟩

@[blueprint "lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-normalized-unbounded-of-le"
  (statement := /-- Let $0<c$ and let $a,a':\mathbb N\to\mathbb N$. If
    $a_n\le a'_n$ for every $n$ and $(a_n)^{1/c^n}$ is unbounded above, then
    $(a'_n)^{1/c^n}$ is also unbounded above. -/)
  (proof := /-- By \cref{def:normalized-unbounded} and \cref{def:normalized-by}, for any
    real bound choose $n$ with $(a_n)^{1/c^n}$ above that bound. Since $0<c$, the
    exponent $1/c^n$ is non-negative, and real powers are monotone in the base on
    non-negative bases, so $(a'_n)^{1/c^n}$ is at least as large. -/)
  (title := /-- Pointwise domination preserves normalized unboundedness -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_normalized_unbounded_of_le
    {c : ℝ} {a a' : ℕ → ℕ}
    (hc_pos : 0 < c)
    (hgrowth : normalized_unbounded c a)
    (hle : ∀ n : ℕ, a n ≤ a' n) :
    normalized_unbounded c a' := by
  intro A
  rcases hgrowth A with ⟨n, hn⟩
  refine ⟨n, lt_of_lt_of_le hn ?_⟩
  unfold normalized_by
  exact Real.rpow_le_rpow
    (by exact_mod_cast Nat.zero_le (a n))
    (by exact_mod_cast hle n)
    (le_of_lt (inv_pos.mpr (pow_pos hc_pos n)))

@[blueprint "lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-denominator-product-mono"
  (statement := /-- Let $W\in\mathbb N$ and let $a,a':\mathbb N\to\mathbb N$. If
    $a_n\le a'_n$ for every $n$, then
    $\prod_{k=0}^N a_k^W\le\prod_{k=0}^N (a'_k)^W$ for every $N$. -/)
  (proof := /-- Expanding \cref{def:denominator-product}, each factor inequality follows
    from $a_k\le a'_k$ by monotonicity of natural powers, and the finite product preserves
    pointwise inequalities between non-negative factors. -/)
  (title := /-- Monotonicity of denominator products under pointwise domination -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_denominator_product_mono
    {W : ℕ} {a a' : ℕ → ℕ}
    (hle : ∀ n : ℕ, a n ≤ a' n) :
    ∀ N : ℕ, denominator_product W a N ≤ denominator_product W a' N := by
  intro N
  unfold denominator_product
  refine Finset.prod_le_prod ?_ ?_
  · intro k hk
    exact Nat.zero_le _
  · intro k hk
    exact Nat.pow_le_pow_left (hle k) W

@[blueprint "lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-weighted-tail-nonneg"
  (statement := /-- Let $d\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$, and
    let $a,b:\mathbb N\to\mathbb N$ be positive sequences. Then every weighted tail
    attached to $a,b$ is non-negative. -/)
  (proof := /-- By \cref{def:positive-nat-seq}, \cref{def:weighted-window}, and
    \cref{def:weighted-tail}, each denominator window is a product of positive real
    powers and is positive, while each numerator is non-negative. Hence every summand in
    the tail is non-negative, and the infinite sum is non-negative. -/)
  (title := /-- Non-negativity of weighted tails -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_weighted_tail_nonneg
    {d : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ}
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b) :
    ∀ N : ℕ, 0 ≤ weighted_tail d w a b N := by
  intro N
  rw [weighted_tail]
  have hwindow_pos : ∀ n : ℕ, 0 < weighted_window d w a n := by
    intro n
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    exact pow_pos (by exact_mod_cast ha_pos (n + j.val) : 0 < (a (n + j.val) : ℝ)) (w j)
  exact tsum_nonneg fun m : ℕ => by
    exact div_nonneg (by exact_mod_cast Nat.zero_le (b (N + 1 + m)))
      (le_of_lt (hwindow_pos (N + 1 + m)))

@[blueprint "lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-weighted-tail-eq-of-eventual-eq"
  (statement := /-- Let $a,a':\mathbb N\to\mathbb N$ agree from index $K$ onward. If
    $K\le N+1$, then the weighted tails after $N$ formed from $a'$ and from $a$ are
    equal. -/)
  (proof := /-- By \cref{def:weighted-tail} and \cref{def:weighted-window}, every window
    appearing in the tail after $N$ uses only indices $N+1+m+j$. These indices are at
    least $K$ when $K\le N+1$, so the assumed eventual equality identifies every
    summand, and therefore the two infinite sums are equal. -/)
  (title := /-- Eventual equality identifies weighted tails -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_weighted_tail_eq_of_eventual_eq
    {d : ℕ} {w : Fin d → ℕ} {a a' b : ℕ → ℕ} {K : ℕ}
    (heq : ∀ n : ℕ, K ≤ n → a' n = a n) :
    ∀ N : ℕ, K ≤ N + 1 → weighted_tail d w a' b N = weighted_tail d w a b N := by
  intro N hKN
  rw [weighted_tail, weighted_tail]
  apply tsum_congr
  intro m
  have hwin : weighted_window d w a' (N + 1 + m) = weighted_window d w a (N + 1 + m) := by
    unfold weighted_window
    apply Finset.prod_congr rfl
    intro j hj
    have hindex : K ≤ N + 1 + m + j.val := by
      omega
    rw [heq (N + 1 + m + j.val) hindex]
  rw [hwin]

@[blueprint "lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-frequent-transfer-of-clamp"
  (statement := /-- Let $a,a':\mathbb N\to\mathbb N$ be such that $a_n\le a'_n$ for
    every $n$ and $a'_n=a_n$ for every $n\ge K$. If $a$ and $b$ are positive, then every
    frequently small normalized weighted-tail product for $a',b$ transfers to the
    corresponding normalized weighted-tail product for $a,b$. -/)
  (proof := /-- Intersect the frequent set with the eventual set $K\le N+1$. On this
    eventual set, \cref{lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-weighted-tail-eq-of-eventual-eq}
    identifies the two tails. The denominator-product comparison from
    \cref{lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-denominator-product-mono}
    and the tail non-negativity from
    \cref{lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-weighted-tail-nonneg}
    then show that the original product is bounded above by the clamped product, so the
    same strict $\epsilon$-bound holds frequently. -/)
  (title := /-- Transfer of frequent smallness from a finite-prefix clamp -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_frequent_transfer_of_clamp
    {d W : ℕ} {w : Fin d → ℕ} {a a' b : ℕ → ℕ} {K : ℕ}
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b)
    (hle : ∀ n : ℕ, a n ≤ a' n)
    (heq : ∀ n : ℕ, K ≤ n → a' n = a n) :
    ∀ epsilon : ℝ, 0 < epsilon →
      (∃ᶠ (N : ℕ) in Filter.atTop,
        (denominator_product W a' (N + d - 1) : ℝ) * weighted_tail d w a' b N < epsilon) →
      ∃ᶠ (N : ℕ) in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon := by
  intro epsilon hepsilon hfreq
  have hevent : ∀ᶠ N : ℕ in Filter.atTop, K ≤ N + 1 := by
    exact Filter.eventually_atTop.2 ⟨K, by
      intro N hN
      omega⟩
  exact (hfreq.and_eventually hevent).mono fun N hN => by
    rcases hN with ⟨hsmall, hKN⟩
    have htail_eq : weighted_tail d w a' b N = weighted_tail d w a b N :=
      erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_weighted_tail_eq_of_eventual_eq
        (d := d) (w := w) (a := a) (a' := a') (b := b) (K := K) heq N hKN
    have hD_le_nat : denominator_product W a (N + d - 1) ≤ denominator_product W a' (N + d - 1) :=
      erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_denominator_product_mono
        (W := W) (a := a) (a' := a') hle (N + d - 1)
    have hD_le : (denominator_product W a (N + d - 1) : ℝ) ≤
        (denominator_product W a' (N + d - 1) : ℝ) := by
      exact_mod_cast hD_le_nat
    have htail_nonneg : 0 ≤ weighted_tail d w a b N :=
      erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_weighted_tail_nonneg
        (d := d) (w := w) (a := a) (b := b) ha_pos hb_pos N
    have hsmall' :
        (denominator_product W a' (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon := by
      simpa [htail_eq] using hsmall
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hD_le htail_nonneg) hsmall'

@[blueprint "lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-clamp-package-weighted-window-mono-of-pointwise-le"
  (statement := /-- Let $d\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$, and
    let $a,a':\mathbb N\to\mathbb N$. If $a_n\le a'_n$ for every $n\in\mathbb N$, then
    $\operatorname{weighted\_window}_{d,w,a}(n)\le
    \operatorname{weighted\_window}_{d,w,a'}(n)$ for every $n\in\mathbb N$. -/)
  (proof := /-- Expand \cref{def:weighted-window}. Each factor in the first finite
    product is at most the corresponding factor in the second product, because natural
    powers preserve order on non-negative real bases and the bases are ordered by the
    pointwise hypothesis. The finite product therefore preserves the inequality. -/)
  (title := /-- Weighted windows are monotone under pointwise domination -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_clamp_package_weighted_window_mono_of_pointwise_le
    {d : ℕ} {w : Fin d → ℕ} {a a' : ℕ → ℕ}
    (hle : ∀ n : ℕ, a n ≤ a' n) :
    ∀ n : ℕ, weighted_window d w a n ≤ weighted_window d w a' n := by
  intro n
  unfold weighted_window
  refine Finset.prod_le_prod ?_ ?_
  · intro j hj
    positivity
  · intro j hj
    exact pow_le_pow_left₀ (by positivity : 0 ≤ (a (n + j.val) : ℝ))
      (by exact_mod_cast hle (n + j.val) :
        (a (n + j.val) : ℝ) ≤ (a' (n + j.val) : ℝ)) (w j)

@[blueprint "lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-clamp-package-normalized-unbounded-of-eventual-eq"
  (statement := /-- Let $c\in\mathbb R$ and let $a,a':\mathbb N\to\mathbb N$. If $a$ is
    normalized-unbounded with parameter $c$ and $a'_n=a_n$ for every $n\ge K$, then
    $a'$ is normalized-unbounded with parameter $c$. -/)
  (proof := /-- Fix a real bound $A$. If $0<c$, then
    \cref{lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-normalized-unbounded-of-le}
    applied to the identity domination $a_n\le a_n$ gives the same normalized
    unboundedness hypothesis for $a$; otherwise use the original hypothesis directly.
    The finitely many normalized values of $a$ before $K$ have a real upper bound,
    obtained by induction on $K$ from \cref{def:normalized-by}. Applying
    \cref{def:normalized-unbounded} to the maximum of this finite-prefix bound and $A$
    gives an index which cannot lie before $K$. At that index the eventual equality
    identifies $a'$ with $a$, so the same normalized value is larger than $A$. -/)
  (title := /-- Eventual equality preserves normalized unboundedness -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_clamp_package_normalized_unbounded_of_eventual_eq
    {c : ℝ} {a a' : ℕ → ℕ} {K : ℕ}
    (hgrowth : normalized_unbounded c a)
    (heq : ∀ n : ℕ, K ≤ n → a' n = a n) :
    normalized_unbounded c a' := by
  intro A
  have hgrowth_source : normalized_unbounded c a := by
    by_cases hc_pos : 0 < c
    · exact
        erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_normalized_unbounded_of_le
          (c := c) (a := a) (a' := a) hc_pos hgrowth (fun n => le_rfl)
    · exact hgrowth
  have hprefix_bound : ∀ K0 : ℕ, ∃ B : ℝ,
      ∀ n : ℕ, n < K0 → normalized_by c a n ≤ B := by
    intro K0
    induction K0 with
    | zero =>
        exact ⟨0, by
          intro n hn
          omega⟩
    | succ K0 ih =>
        rcases ih with ⟨B, hB⟩
        refine ⟨max B (normalized_by c a K0), ?_⟩
        intro n hn
        have hnle : n ≤ K0 := Nat.lt_succ_iff.mp hn
        rcases lt_or_eq_of_le hnle with hlt | rfl
        · exact le_trans (hB n hlt) (le_max_left B (normalized_by c a K0))
        · exact le_max_right B (normalized_by c a n)
  rcases hprefix_bound K with ⟨B, hB⟩
  rcases hgrowth_source (max A B) with ⟨n, hn⟩
  have hKn : K ≤ n := by
    by_contra hnot
    have hnlt : n < K := Nat.lt_of_not_ge hnot
    have hleB : normalized_by c a n ≤ B := hB n hnlt
    have hlemax : normalized_by c a n ≤ max A B := le_trans hleB (le_max_right A B)
    exact not_lt_of_ge hlemax hn
  refine ⟨n, ?_⟩
  have hnA : A < normalized_by c a n := lt_of_le_of_lt (le_max_left A B) hn
  have heq_n : a' n = a n := heq n hKn
  simpa [normalized_by, heq_n] using hnA

@[blueprint "lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-clamp-package-clamp-all-index-window-lower"
  (statement := /-- Let $d\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$, let
    $a:\mathbb N\to\mathbb N$, and let $\tau\in\mathbb R$. Assume that $0<d$, that the
    last weight is positive, that $a$ is a positive non-decreasing sequence, that
    $0<\tau$, and that
    $(n+1)^{1+\tau}\le\operatorname{weighted\_window}_{d,w,a}(n)$ for all sufficiently
    large $n$. Then there is $K\in\mathbb N$ such that the finite-prefix clamp
    $a^{(K)}_n=a_K$ for $n<K$ and $a^{(K)}_n=a_n$ otherwise satisfies
    $(n+1)^{1+\tau}\le\operatorname{weighted\_window}_{d,w,a^{(K)}}(n)$ for every
    $n\in\mathbb N$. -/)
  (proof := /-- Choose $N_0$ so that the eventual lower bound holds for every
    $n\ge N_0$, and put $S=\sum_{j:\operatorname{Fin}(d)}w_j$. By
    \cref{def:last-weight-positive}, the last weight is at least $1$, so $S>0$. Let
    $B\ge 1$ bound the finitely many quantities $(n+1)^{1+\tau}$ with $n<N_0$.
    Choose $m$ so large that $B^S\le (m+1)^{1+\tau}$ and $m\ge N_0$. Since every
    factor in the window at $m$ is at most $a_{m+d-1}$ by monotonicity of $a$,
    \cref{def:weighted-window} gives
    $B^S\le a_{m+d-1}^S$, hence $B\le a_{m+d-1}$. Take a cutoff $K$ past both
    $m+d-1$ and the finite prefix. For $n\ge N_0$, the clamp dominates $a$ pointwise,
    and
    \cref{lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-clamp-package-weighted-window-mono-of-pointwise-le}
    transfers the eventual lower bound to the clamped window. For $n<N_0$, all indices
    in the length-$d$ window lie before $K$, so \cref{def:weighted-window} identifies
    the clamped window with $a_K^S$, which is at least $B$ and hence at least
    $(n+1)^{1+\tau}$. -/)
  (title := /-- A finite-prefix clamp makes an eventual window bound all-index -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_clamp_package_clamp_all_index_window_lower
    {d : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ} {tau : ℝ}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (htau_pos : 0 < tau)
    (hwindow_eventual : ∀ᶠ n : ℕ in Filter.atTop,
      (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a n) :
    ∃ K : ℕ,
      ∀ n : ℕ,
        (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤
          weighted_window d w (fun n : ℕ => if n < K then a K else a n) n := by
  classical
  rcases Filter.eventually_atTop.1 hwindow_eventual with ⟨N0, hwindow_ge⟩
  let S : ℕ := ∑ j : Fin d, w j
  let jlast : Fin d := ⟨d - 1, by omega⟩
  have hjlast : jlast.val + 1 = d := by
    dsimp [jlast]
    omega
  have hS_pos : 0 < S := by
    have hjpos : 0 < w jlast := lt_of_lt_of_le Nat.zero_lt_one (hlast jlast hjlast)
    dsimp [S]
    have hjle : w jlast ≤ ∑ j : Fin d, w j := by
      exact Finset.single_le_sum (fun j hj => Nat.zero_le (w j)) (Finset.mem_univ jlast)
    exact lt_of_lt_of_le hjpos hjle
  have hS_ne : S ≠ 0 := Nat.ne_of_gt hS_pos
  have hprefix_bound_all : ∀ M : ℕ, ∃ B : ℝ, 1 ≤ B ∧
      ∀ n : ℕ, n < M → (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ B := by
    intro M
    induction M with
    | zero =>
        exact ⟨1, le_rfl, by
          intro n hn
          omega⟩
    | succ N ih =>
        rcases ih with ⟨B, hB_one, hB⟩
        refine ⟨max B (((N + 1 : ℕ) : ℝ) ^ (1 + tau)), ?_, ?_⟩
        · exact le_trans hB_one (le_max_left B (((N + 1 : ℕ) : ℝ) ^ (1 + tau)))
        · intro n hn
          have hnle : n ≤ N := Nat.lt_succ_iff.mp hn
          by_cases hlt : n < N
          · exact le_trans (hB n hlt)
              (le_max_left B (((N + 1 : ℕ) : ℝ) ^ (1 + tau)))
          · have hn_eq : n = N := by omega
            subst n
            exact le_max_right B (((N + 1 : ℕ) : ℝ) ^ (1 + tau))
  rcases hprefix_bound_all N0 with ⟨B, hB_one, hB_prefix⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max (B ^ S) (((N0 + 1 : ℕ) : ℝ)))
  have hmB_lt : B ^ S < (m : ℝ) := lt_of_le_of_lt
    (le_max_left (B ^ S) (((N0 + 1 : ℕ) : ℝ))) hm
  have hmN_lt : (((N0 + 1 : ℕ) : ℝ)) < (m : ℝ) := lt_of_le_of_lt
    (le_max_right (B ^ S) (((N0 + 1 : ℕ) : ℝ))) hm
  have hmN : N0 ≤ m := by
    have hsucc : N0 + 1 ≤ m := by
      exact_mod_cast le_of_lt hmN_lt
    omega
  have hBpow_le_msucc : B ^ S ≤ (((m + 1 : ℕ) : ℝ)) := by
    have hm_le_succ : (m : ℝ) ≤ (((m + 1 : ℕ) : ℝ)) := by
      exact_mod_cast Nat.le_succ m
    exact le_trans (le_of_lt hmB_lt) hm_le_succ
  have hmsucc_one : (1 : ℝ) ≤ (((m + 1 : ℕ) : ℝ)) := by
    exact_mod_cast Nat.succ_pos m
  have hBpow_le_lower : B ^ S ≤ (((m + 1 : ℕ) : ℝ) ^ (1 + tau)) := by
    have hm_le_pow : (((m + 1 : ℕ) : ℝ)) ≤ (((m + 1 : ℕ) : ℝ) ^ (1 + tau)) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hmsucc_one (by linarith : (1 : ℝ) ≤ 1 + tau)
    exact le_trans hBpow_le_msucc hm_le_pow
  have hwindow_upper : weighted_window d w a m ≤ ((a (m + d - 1) : ℝ) ^ S) := by
    unfold weighted_window
    have hprod_le : (∏ j : Fin d, (a (m + j.val) : ℝ) ^ w j) ≤
        ∏ j : Fin d, (a (m + d - 1) : ℝ) ^ w j := by
      refine Finset.prod_le_prod ?_ ?_
      · intro j hj
        positivity
      · intro j hj
        have hidx : m + j.val ≤ m + d - 1 := by
          have hjlt : j.val < d := j.isLt
          omega
        exact pow_le_pow_left₀ (by positivity : 0 ≤ (a (m + j.val) : ℝ))
          (by exact_mod_cast ha_mono hidx :
            (a (m + j.val) : ℝ) ≤ (a (m + d - 1) : ℝ)) (w j)
    calc
      (∏ j : Fin d, (a (m + j.val) : ℝ) ^ w j) ≤
          ∏ j : Fin d, (a (m + d - 1) : ℝ) ^ w j := hprod_le
      _ = (a (m + d - 1) : ℝ) ^ S := by
          simpa [S] using
            (Finset.prod_pow_eq_pow_sum (Finset.univ : Finset (Fin d)) w
              (a (m + d - 1) : ℝ))
  have hBpow_le_a_terminal : B ^ S ≤ (a (m + d - 1) : ℝ) ^ S :=
    le_trans hBpow_le_lower (le_trans (hwindow_ge m hmN) hwindow_upper)
  have hB_le_a_terminal : B ≤ (a (m + d - 1) : ℝ) :=
    le_of_pow_le_pow_left₀ hS_ne (by positivity : 0 ≤ (a (m + d - 1) : ℝ))
      hBpow_le_a_terminal
  let K : ℕ := m + d + N0
  let aClamp : ℕ → ℕ := fun n : ℕ => if n < K then a K else a n
  have hterminal_le_K : m + d - 1 ≤ K := by
    dsimp [K]
    omega
  have hB_le_aK : B ≤ (a K : ℝ) :=
    le_trans hB_le_a_terminal (by exact_mod_cast ha_mono hterminal_le_K)
  have hle_clamp : ∀ r : ℕ, a r ≤ aClamp r := by
    intro r
    by_cases hr : r < K
    · have hrle : r ≤ K := Nat.le_of_lt hr
      simpa [aClamp, hr] using ha_mono hrle
    · simp [aClamp, hr]
  have hwindow_le_clamp : ∀ n : ℕ, weighted_window d w a n ≤ weighted_window d w aClamp n :=
    erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_clamp_package_weighted_window_mono_of_pointwise_le
      (d := d) (w := w) (a := a) (a' := aClamp) hle_clamp
  refine ⟨K, ?_⟩
  intro n
  change (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w aClamp n
  by_cases hnlarge : N0 ≤ n
  · exact le_trans (hwindow_ge n hnlarge) (hwindow_le_clamp n)
  · have hnlt : n < N0 := Nat.lt_of_not_ge hnlarge
    have hidx : ∀ j : Fin d, n + j.val < K := by
      intro j
      have hjlt : j.val < d := j.isLt
      dsimp [K]
      omega
    have hwindow_eq : weighted_window d w aClamp n = (a K : ℝ) ^ S := by
      unfold weighted_window
      calc
        (∏ j : Fin d, (aClamp (n + j.val) : ℝ) ^ w j) =
            ∏ j : Fin d, (a K : ℝ) ^ w j := by
              apply Finset.prod_congr rfl
              intro j hj
              simp [aClamp, hidx j]
        _ = (a K : ℝ) ^ S := by
              simpa [S] using
                (Finset.prod_pow_eq_pow_sum (Finset.univ : Finset (Fin d)) w (a K : ℝ))
    have haK_one : (1 : ℝ) ≤ (a K : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (ha_pos K)
    have hB_le_window : B ≤ weighted_window d w aClamp n := by
      calc
        B ≤ (a K : ℝ) := hB_le_aK
        _ ≤ (a K : ℝ) ^ S := le_self_pow₀ haK_one hS_ne
        _ = weighted_window d w aClamp n := hwindow_eq.symm
    exact le_trans (hB_prefix n hnlt) hB_le_window

@[blueprint "lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-clamp-package"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    let $a,b:\mathbb N\to\mathbb N$, and let $c\in\mathbb R$. Assume that $0<d$, that
    the last weight $w_{d-1}$ is positive, that $a$ and $b$ are positive sequences, and
    that $a$ is non-decreasing. Assume that there exist real numbers $\eta,\tau$ with
    $0<\eta<\tau$ such that $b_n\le(n+1)^\eta$ for every $n\in\mathbb N$ and
    $(n+1)^{1+\tau}\le\operatorname{weighted\_window}_{d,w,a}(n)$ for all sufficiently
    large $n$. Assume also that $a$ is normalized-unbounded with parameter $c$.
    Then there is $K\in\mathbb N$ such that, for
    $a^{(K)}_n=a_K$ if $n<K$ and $a^{(K)}_n=a_n$ otherwise, the sequence $a^{(K)}$ is
    positive and non-decreasing, there exist real numbers $\eta,\tau$ with
    $0<\eta<\tau$ such that $b_n\le(n+1)^\eta$ for every $n\in\mathbb N$ and
    $(n+1)^{1+\tau}\le\operatorname{weighted\_window}_{d,w,a^{(K)}}(n)$ for every
    $n\in\mathbb N$, the sequence $a^{(K)}$ is normalized-unbounded with parameter $c$,
    and, for every $\epsilon>0$, frequent smallness as $N\to\infty$ of
    $\operatorname{denominator\_product}_{W,a^{(K)}}(N+d-1)
      \operatorname{weighted\_tail}_{d,w,a^{(K)},b}(N)<\epsilon$
    implies frequent smallness as $N\to\infty$ of
    $\operatorname{denominator\_product}_{W,a}(N+d-1)
      \operatorname{weighted\_tail}_{d,w,a,b}(N)<\epsilon$. -/)
  (proof := /-- Choose $\eta,\tau$ from the eventual polynomial hypothesis. Since
    $0<\eta<\tau$, one has $0<\tau$, so
    \cref{lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-clamp-package-clamp-all-index-window-lower}
    supplies a cutoff $K$ for which the finite-prefix clamp has the required all-index
    weighted-window lower bound with this same $\tau$. The positivity, monotonicity,
    pointwise domination, and eventual equality of the clamp are supplied by
    \cref{lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-clamp-basic}.
    The eventual equality preserves normalized unboundedness by
    \cref{lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-clamp-package-normalized-unbounded-of-eventual-eq}.
    Finally, the domination and eventual equality hypotheses from the clamp are exactly
    the inputs needed for the frequent-smallness transfer in
    \cref{lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-frequent-transfer-of-clamp}. -/)
  (title := /-- Finite-prefix clamp package -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_clamp_package
    {d W : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ} {c : ℝ}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b)
    (ha_mono : Monotone a)
    (hpoly : ∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a n))
    (hgrowth : normalized_unbounded c a) :
    ∃ K : ℕ,
      positive_nat_seq (fun n : ℕ => if n < K then a K else a n) ∧
      Monotone (fun n : ℕ => if n < K then a K else a n) ∧
      (∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
        (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
        (∀ n : ℕ,
          (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤
            weighted_window d w (fun n : ℕ => if n < K then a K else a n) n)) ∧
      normalized_unbounded c (fun n : ℕ => if n < K then a K else a n) ∧
      (∀ epsilon : ℝ, 0 < epsilon →
        (∃ᶠ (N : ℕ) in Filter.atTop,
          (denominator_product W (fun n : ℕ => if n < K then a K else a n) (N + d - 1) : ℝ) *
              weighted_tail d w (fun n : ℕ => if n < K then a K else a n) b N < epsilon) →
        ∃ᶠ (N : ℕ) in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon) := by
  rcases hpoly with ⟨eta, tau, heta_pos, heta_tau, hb_bound, hwindow_eventual⟩
  have htau_pos : 0 < tau := lt_trans heta_pos heta_tau
  rcases
    erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_clamp_package_clamp_all_index_window_lower
      (d := d) (w := w) (a := a) (tau := tau) hd hlast ha_pos ha_mono htau_pos
      hwindow_eventual with
    ⟨K, hwindow_all⟩
  rcases
    erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_clamp_basic
      (a := a) ha_pos ha_mono K with
    ⟨hclamp_pos, hclamp_mono, hle, heq⟩
  have hgrowth_clamp :
      normalized_unbounded c (fun n : ℕ => if n < K then a K else a n) :=
    erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_clamp_package_normalized_unbounded_of_eventual_eq
      (c := c) (a := a) (a' := fun n : ℕ => if n < K then a K else a n) (K := K)
      hgrowth heq
  have htransfer :
      ∀ epsilon : ℝ, 0 < epsilon →
        (∃ᶠ (N : ℕ) in Filter.atTop,
          (denominator_product W (fun n : ℕ => if n < K then a K else a n) (N + d - 1) : ℝ) *
              weighted_tail d w (fun n : ℕ => if n < K then a K else a n) b N < epsilon) →
        ∃ᶠ (N : ℕ) in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon :=
    erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_frequent_transfer_of_clamp
      (d := d) (W := W) (w := w) (a := a)
      (a' := fun n : ℕ => if n < K then a K else a n) (b := b) (K := K)
      ha_pos hb_pos hle heq
  exact ⟨K, hclamp_pos, hclamp_mono,
    ⟨eta, tau, heta_pos, heta_tau, hb_bound, hwindow_all⟩, hgrowth_clamp, htransfer⟩

@[blueprint "lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-auxiliary"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Assume that $0<d$, that $W$ is a maximum of $w$, that the last
    weight is positive, and that $c$ is the unique positive root of the weighted
    polynomial attached to $(d,w,W)$. Assume that $a$ and $b$ are positive, that $a$ is
    non-decreasing, that there exist real numbers $\eta,\tau$ with $0<\eta<\tau$ such
    that $b_n\le(n+1)^\eta$ for every $n$ and
    $(n+1)^{1+\tau}\le\prod_{j:\operatorname{Fin}(d)}a_{n+j}^{w_j}$ for all sufficiently
    large $n$, and that $(a_n)^{1/c^n}$ is unbounded above. Then there is a sequence
    $a':\mathbb N\to\mathbb N$ such that $a'$ is positive and non-decreasing, there
    exist real numbers $\eta',\tau'$ with $0<\eta'<\tau'$ such that
    $b_n\le(n+1)^{\eta'}$ for every $n$ and
    $(n+1)^{1+\tau'}\le\prod_{j:\operatorname{Fin}(d)}(a'_{n+j})^{w_j}$ for every
    $n$, the sequence $(a'_n)^{1/c^n}$ is unbounded above, and for every
    $\epsilon>0$, if
    \[
      \left(\prod_{k=0}^{N+d-1}(a'_k)^W\right)
      \sum_{m=0}^\infty
        \frac{b_{N+1+m}}{\prod_{j:\operatorname{Fin}(d)}(a'_{N+1+m+j})^{w_j}}
      < \epsilon
    \]
    holds frequently as $N\to\infty$, then
    \[
      \left(\prod_{k=0}^{N+d-1}a_k^W\right)
      \sum_{m=0}^\infty
        \frac{b_{N+1+m}}{\prod_{j:\operatorname{Fin}(d)}a_{N+1+m+j}^{w_j}}
      < \epsilon
    \]
    also holds frequently as $N\to\infty$. -/)
  (proof := /-- By
    \cref{lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-clamp-package},
    choose a cutoff $K$ for the finite-prefix clamp $a^{(K)}$. The package gives exactly
    the positivity, monotonicity, all-index polynomial bounds, normalized unboundedness,
    and frequent weighted-tail transfer required for the existential conclusion. -/)
  (title := /-- Auxiliary finite-prefix transfer for eventual weighted tails -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_auxiliary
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
      (∀ᶠ n : ℕ in Filter.atTop,
        (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a n))
    (hgrowth : normalized_unbounded c a) :
    ∃ a' : ℕ → ℕ,
      positive_nat_seq a' ∧
      Monotone a' ∧
      (∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
        (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
        (∀ n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a' n)) ∧
      normalized_unbounded c a' ∧
      (∀ epsilon : ℝ, 0 < epsilon →
        (∃ᶠ (N : ℕ) in Filter.atTop,
          (denominator_product W a' (N + d - 1) : ℝ) * weighted_tail d w a' b N < epsilon) →
        ∃ᶠ (N : ℕ) in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon) := by
  rcases
    erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_clamp_package
      (d := d) (W := W) (w := w) (a := a) (b := b) (c := c) hd hlast ha_pos hb_pos
      ha_mono hpoly hgrowth with
    ⟨K, hK⟩
  exact ⟨fun n : ℕ => if n < K then a K else a n, hK⟩

@[blueprint "lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-apply-auxiliary"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Suppose that the all-index weighted-tail principle holds for this
    fixed $d,W,w,c$, and suppose that an auxiliary sequence $a'$ is available with the
    all-index hypotheses required by that principle and with the transfer property from
    frequently small normalized weighted-tail products for $a',b$ to those for $a,b$.
    Then $a,b$ have frequently small normalized weighted-tail products. -/)
  (proof := /-- Choose the auxiliary sequence $a'$ from the auxiliary package. The
    all-index principle applies to $a'$ and $b$, because the package supplies positivity,
    monotonicity, the all-index polynomial bounds, and unbounded normalized growth. The
    transfer component of the same package sends this frequent smallness conclusion back
    to the original sequences $a,b$. -/)
  (title := /-- Applying the auxiliary finite-prefix package -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_apply_auxiliary
    {d W : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ} {c : ℝ}
    (hall : ∀ {a' b' : ℕ → ℕ},
      positive_nat_seq a' →
      positive_nat_seq b' →
      Monotone a' →
      (∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
        (∀ n : ℕ, (b' n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
        (∀ n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a' n)) →
      normalized_unbounded c a' →
      ∀ epsilon : ℝ, 0 < epsilon →
        ∃ᶠ (N : ℕ) in Filter.atTop,
          (denominator_product W a' (N + d - 1) : ℝ) *
            weighted_tail d w a' b' N < epsilon)
    (hb_pos : positive_nat_seq b)
    (haux : ∃ a' : ℕ → ℕ,
      positive_nat_seq a' ∧
      Monotone a' ∧
      (∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
        (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
        (∀ n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a' n)) ∧
      normalized_unbounded c a' ∧
      (∀ epsilon : ℝ, 0 < epsilon →
        (∃ᶠ (N : ℕ) in Filter.atTop,
          (denominator_product W a' (N + d - 1) : ℝ) * weighted_tail d w a' b N < epsilon) →
        ∃ᶠ (N : ℕ) in Filter.atTop,
          (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon)) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ (N : ℕ) in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon := by
  rcases haux with ⟨a', ha_pos', ha_mono', hpoly', hgrowth', htransfer⟩
  intro epsilon hepsilon
  exact htransfer epsilon hepsilon (hall ha_pos' hb_pos ha_mono' hpoly' hgrowth' epsilon hepsilon)

@[blueprint "lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Assume that $0<d$, that $W$ is a maximum of $w$, that the last
    weight is positive, and that $c$ is the unique positive root of the weighted
    polynomial attached to $(d,w,W)$. Assume the following all-index principle for this
    fixed $d,W,w,c$: for every pair of positive sequences $a',b'$ with $a'$ non-decreasing,
    if there exist real numbers $\eta,\tau$ with $0<\eta<\tau$ such that
    $b'_n\le (n+1)^\eta$ and
    $(n+1)^{1+\tau}\le\prod_{j:\operatorname{Fin}(d)}(a'_{n+j})^{w_j}$ for every
    $n\in\mathbb N$, and if $(a'_n)^{1/c^n}$ is unbounded above, then for every
    $\epsilon>0$ the inequality
    $\left(\prod_{k=0}^{N+d-1}(a'_k)^W\right)
      \sum_{m=0}^{\infty} b'_{N+1+m}/
        \prod_{j:\operatorname{Fin}(d)}(a'_{N+1+m+j})^{w_j}<\epsilon$
    holds frequently as $N\to\infty$. If $a$ and $b$ are positive, $a$ is
    non-decreasing, there exist real
    numbers $\eta,\tau$ with $0<\eta<\tau$ such that $b_n\le (n+1)^\eta$ for every
    $n\in\mathbb N$ and
    $(n+1)^{1+\tau}\le\prod_{j:\operatorname{Fin}(d)}a_{n+j}^{w_j}$ for all sufficiently
    large $n$, and $a_n^{1/c^n}$ is unbounded above, then for every $\epsilon>0$ the
    inequality
    $\left(\prod_{k=0}^{N+d-1}a_k^W\right)
      \sum_{m=0}^{\infty} b_{N+1+m}/
        \prod_{j:\operatorname{Fin}(d)}a_{N+1+m+j}^{w_j}<\epsilon$
    holds frequently as $N\to\infty$. -/)
  (proof := /-- By
    \cref{lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-auxiliary},
    choose a positive non-decreasing auxiliary sequence $a'$ for which the numerator bound
    for $b$, the all-index denominator lower bound, and unbounded normalized growth hold,
    and for which frequently small normalized tail products transfer back to $a,b$. Then
    \cref{lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier-apply-auxiliary}
    applies the supplied all-index hypothesis to $a'$ and $b$ and uses the transfer
    property to obtain the asserted frequently small normalized tail products for the
    original sequences. -/)
  (title := /-- Finite-prefix frontier for eventual weighted tails -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier
    {d W : ℕ} {w : Fin d → ℕ} {a b : ℕ → ℕ} {c : ℝ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (hlast : last_weight_positive d w)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (hall : ∀ {a' b' : ℕ → ℕ},
      positive_nat_seq a' →
      positive_nat_seq b' →
      Monotone a' →
      (∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
        (∀ n : ℕ, (b' n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
        (∀ n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a' n)) →
      normalized_unbounded c a' →
      ∀ epsilon : ℝ, 0 < epsilon →
        ∃ᶠ (N : ℕ) in Filter.atTop,
          (denominator_product W a' (N + d - 1) : ℝ) *
            weighted_tail d w a' b' N < epsilon)
    (ha_pos : positive_nat_seq a)
    (hb_pos : positive_nat_seq b)
    (ha_mono : Monotone a)
    (hpoly : ∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a n))
    (hgrowth : normalized_unbounded c a) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ (N : ℕ) in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon := by
  exact
    erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_apply_auxiliary
      (d := d) (W := W) (w := w) (a := a) (b := b) (c := c) hall hb_pos
      (erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier_auxiliary
        (d := d) (W := W) (w := w) (a := a) (b := b) (c := c) hd hW hlast hc ha_pos
        hb_pos ha_mono hpoly hgrowth)

@[blueprint "lem:erdos1051-eventual-weighted-tail-product-liminf-zero"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Assume that $0<d$, that $W$ is a maximum of $w$, that the last
    weight is positive, and that $c$ is the unique positive root of the weighted
    polynomial attached to $(d,w,W)$. Assume that $a$ and $b$ are positive integer
    sequences and that $a$ is non-decreasing. Suppose that there are real numbers
    $\eta,\tau$ with $0<\eta<\tau$ such that $b_n\le (n+1)^\eta$ for every
    $n\in\mathbb N$ and
    $(n+1)^{1+\tau}\le\prod_{j:\operatorname{Fin}(d)}a_{n+j}^{w_j}$ for all sufficiently
    large $n$. If $a_n^{1/c^n}$ is unbounded above, then for every $\epsilon>0$ the
    inequality
    $\left(\prod_{k=0}^{N+d-1}a_k^W\right)
      \sum_{m=0}^{\infty} b_{N+1+m}/
        \prod_{j:\operatorname{Fin}(d)}a_{N+1+m+j}^{w_j}<\epsilon$
    holds frequently as $N\to\infty$. -/)
  (proof := /-- Apply
    \cref{lem:erdos1051-eventual-weighted-tail-product-liminf-zero-finite-prefix-frontier}
    to reduce the eventual denominator lower bound to a finite-prefix modification problem.
    The all-index principle required by that frontier is supplied by
    \cref{lem:erdos1051-eventual-weighted-tail-product-liminf-zero-all-index-bridge}. -/)
  (title := /-- Eventual bounds give arbitrarily small normalized tails -/)
  (latexEnv := "lemma")]
lemma erdos1051_eventual_weighted_tail_product_liminf_zero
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
      (∀ᶠ n : ℕ in Filter.atTop,
        (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a n))
    (hgrowth : normalized_unbounded c a) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ (N : ℕ) in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon := by
  exact
    erdos1051_eventual_weighted_tail_product_liminf_zero_finite_prefix_frontier
      (d := d) (W := W) (w := w) (a := a) (b := b) (c := c) hd hW hlast hc
      (fun {a'} {b'} ha_pos' hb_pos' ha_mono' hpoly' hgrowth' =>
        erdos1051_eventual_weighted_tail_product_liminf_zero_all_index_bridge
          (d := d) (W := W) (w := w) (a := a') (b := b') (c := c) hd hW hlast hc
          ha_pos' hb_pos' ha_mono' hpoly' hgrowth')
      ha_pos hb_pos ha_mono hpoly hgrowth

@[blueprint "lem:erdos1051-general-irrationality-eventual"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Assume that $0<d$, that $W$ is a maximum of the weights $w$, that
    the last weight is positive, and that $c$ is the unique positive root of
    $P_w(X)=(X-1)\sum_{j=0}^{d-1}w_jX^j-WX^{d-1}$. Assume that $a$ and $b$ are positive
    integer sequences and that $a$ is non-decreasing. If there are real numbers
    $\eta,\tau$ with $0<\eta<\tau$ such that $b_n\le(n+1)^\eta$ for every
    $n\in\mathbb N$ and
    $(n+1)^{1+\tau}\le a_n^{w_0}a_{n+1}^{w_1}\cdots a_{n+d-1}^{w_{d-1}}$ for all
    sufficiently large $n$, and if $a_n^{1/c^n}$ is unbounded above, then
    $\sum_{n\ge0} b_n/(a_n^{w_0}a_{n+1}^{w_1}\cdots a_{n+d-1}^{w_{d-1}})$ is irrational. -/)
  (proof := /-- Put
    $z_n=b_n/\prod_{j:\operatorname{Fin}(d)}a_{n+j}^{w_j}\in\mathbb Q$ and
    $D_N=\prod_{k=0}^{N+d-1}a_k^W$. The summands $z_n$ are positive by
    \cref{lem:erdos1051-eventual-rational-summand-positive}, and their casts to
    $\mathbb R$ are the summands of the weighted series by
    \cref{lem:erdos1051-eventual-rational-summand-cast}. The eventual convergence lemma
    \cref{lem:erdos1051-eventual-weighted-series-converges} therefore gives the required
    real sum. The multipliers $D_N$ are positive by
    \cref{lem:erdos1051-eventual-denominator-product-positive}, and
    \cref{lem:weighted-partial-sums-integral} gives integrality of $D_N$ times every
    rational partial sum. If the weighted series were rational, then
    \cref{lem:mahler-criterion} would give an eventual lower bound
    $\epsilon\le D_N$ times the remaining real tail. On the other hand,
    \cref{lem:erdos1051-eventual-weighted-tail-product-liminf-zero} gives frequently many
    $N$ for which the same normalized tail is strictly less than $\epsilon$. Choosing such
    an $N$ after the Mahler lower bound holds and using the tail identity from the
    summation statement gives the contradiction $\epsilon<\epsilon$. -/)
  (title := /-- Eventual polynomial hypotheses suffice in the weighted theorem -/)
  (latexEnv := "lemma")]
lemma erdos1051_general_irrationality_eventual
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
      (∀ᶠ n : ℕ in Filter.atTop,
        (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤ weighted_window d w a n))
    (hgrowth : normalized_unbounded c a) :
    Irrational (weighted_series d w a b) := by
  classical
  change weighted_series d w a b ∉ Set.range ((↑) : ℚ → ℝ)
  intro hS_rat
  let z : ℕ → ℚ := fun n : ℕ => (b n : ℚ) / weighted_window_rat d w a n
  let D : ℕ → ℕ := fun N : ℕ => denominator_product W a (N + d - 1)
  have hz_pos : ∀ n : ℕ, 0 < z n := by
    intro n
    simpa [z] using
      erdos1051_eventual_rational_summand_positive (d := d) (w := w) (a := a) (b := b)
        ha_pos hb_pos n
  have hz_nonneg : ∀ n : ℕ, 0 ≤ z n := fun n => le_of_lt (hz_pos n)
  have hz_pos_inf : Set.Infinite {n : ℕ | 0 < z n} := by
    have hset : {n : ℕ | 0 < z n} = Set.univ := by
      ext n
      constructor
      · intro _
        trivial
      · intro _
        exact hz_pos n
    simpa [hset] using (Set.infinite_univ : Set.Infinite (Set.univ : Set ℕ))
  have hterm_cast :
      ∀ n : ℕ, (z n : ℝ) = (b n : ℝ) / weighted_window d w a n := by
    intro n
    simpa [z] using
      erdos1051_eventual_rational_summand_cast (d := d) (w := w) (a := a) (b := b) n
  have hsummable : Summable (fun n : ℕ => (b n : ℝ) / weighted_window d w a n) :=
    erdos1051_eventual_weighted_series_converges (d := d) (w := w) (a := a) (b := b)
      hd ha_pos hb_pos hpoly
  have hsum : HasSum (fun n : ℕ => (z n : ℝ)) (weighted_series d w a b) := by
    rw [weighted_series]
    have hfun : (fun n : ℕ => (z n : ℝ)) =
        fun n : ℕ => (b n : ℝ) / weighted_window d w a n := by
      funext n
      exact hterm_cast n
    rw [hfun]
    exact hsummable.hasSum
  have hD_pos : ∀ N : ℕ, 0 < D N := by
    intro N
    simpa [D] using
      erdos1051_eventual_denominator_product_positive (W := W) (a := a) ha_pos (N + d - 1)
  have hpartial_int :
      ∀ N : ℕ,
        ∃ m : ℤ,
          (D N : ℚ) * (∑ n ∈ Finset.range (N + 1), z n) = (m : ℚ) := by
    intro N
    simpa [D, z] using
      weighted_partial_sums_integral (d := d) (W := W) (w := w) (a := a) (b := b)
        hd hW ha_pos N
  have hS_rat' : rational_real (weighted_series d w a b) := by
    simpa [rational_real] using hS_rat
  obtain ⟨epsilon, hepsilon_pos, hmahler_eventual⟩ :=
    mahler_criterion z D (weighted_series d w a b) hz_nonneg hz_pos_inf hsum hD_pos
      hpartial_int hS_rat'
  have hsmall_freq :
      ∃ᶠ (N : ℕ) in Filter.atTop,
        (D N : ℝ) * weighted_tail d w a b N < epsilon := by
    simpa [D] using
      erdos1051_eventual_weighted_tail_product_liminf_zero (d := d) (W := W) (w := w)
        (a := a) (b := b) (c := c) hd hW hlast hc ha_pos hb_pos ha_mono hpoly hgrowth
        epsilon hepsilon_pos
  obtain ⟨N, hsmallN, hmahlerN⟩ :=
    (hsmall_freq.and_eventually hmahler_eventual).exists
  let partialR : ℝ := ∑ n ∈ Finset.range (N + 1), (z n : ℝ)
  have htail_hasSum :
      HasSum (fun n : ℕ => (z (n + (N + 1)) : ℝ))
        (weighted_series d w a b - partialR) := by
    rw [hasSum_nat_add_iff (f := fun n : ℕ => (z n : ℝ))
      (g := weighted_series d w a b - partialR) (k := N + 1)]
    simpa [partialR, sub_add_cancel] using hsum
  have htail_eq : weighted_series d w a b - partialR = weighted_tail d w a b N := by
    rw [← htail_hasSum.tsum_eq]
    unfold weighted_tail
    refine tsum_congr ?_
    intro m
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hterm_cast (m + (N + 1))
  have hmahler_tail : epsilon ≤ (D N : ℝ) * weighted_tail d w a b N := by
    simpa [partialR, htail_eq] using hmahlerN
  linarith

@[blueprint "lem:weighted-series-ones-eq-unweighted"
  (statement := /-- For every natural number $d$ and every sequence
    $a:\mathbb N\to\mathbb N$, the weighted series of length $d$ with weight function
    $\operatorname{Fin}(d)\to\mathbb N$ identically equal to $1$ and numerator sequence
    $\mathbb N\to\mathbb N$ identically equal to $1$ is equal to the unweighted reciprocal
    window series of length $d$ attached to $a$. -/)
  (proof := /-- Expanding \cref{def:weighted-series, def:weighted-window,
    def:unweighted-series, def:unweighted-window}, the left-hand side has summand
    $(1:\mathbb R)/\prod_{j:\operatorname{Fin}(d)}(a_{n+j})^1$. For each $n$, this is
    equal to $\left(\prod_{j:\operatorname{Fin}(d)}a_{n+j}\right)^{-1}$, which is exactly
    the corresponding summand of the right-hand side. Therefore the two infinite sums are
    equal. -/)
  (title := /-- Ones weights recover the unweighted series -/)
  (latexEnv := "lemma")]
lemma weighted_series_ones_eq_unweighted
    (d : ℕ) (a : ℕ → ℕ) :
    weighted_series d (fun _ : Fin d => 1) a (fun _ : ℕ => 1) = unweighted_series d a := by
  simp [weighted_series, unweighted_series, weighted_window, unweighted_window]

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
  rw [is_sharp_base] at hpsi
  rcases hpsi with ⟨hpsi_gt_one, hpsi_eq, hpsi_unique⟩
  have hfin_sum_eq (x : ℝ) :
      (∑ j : Fin d, x ^ j.val) = ∑ i ∈ Finset.range d, x ^ i := by
    simpa using (Fin.sum_univ_eq_sum_range (fun i : ℕ => x ^ i) d)
  have hgeom (x : ℝ) :
      (x - 1) * (∑ j : Fin d, x ^ j.val) = x ^ d - 1 := by
    rw [hfin_sum_eq]
    simpa using (mul_geom_sum x d)
  have heval (x : ℝ) :
      Polynomial.eval x (weight_polynomial d (fun _ : Fin d => 1) 1) =
        (x - 1) * (∑ j : Fin d, x ^ j.val) - x ^ (d - 1) := by
    simp [weight_polynomial, Polynomial.eval_finset_sum]
  refine ⟨?_, ?_, ?_⟩
  · rw [is_weight_maximum]
    refine ⟨?_, ?_⟩
    · intro j
      simp
    · exact ⟨⟨0, hd⟩, rfl⟩
  · rw [last_weight_positive]
    intro j hj
    simp
  · rw [unique_positive_root]
    refine ⟨by linarith, ?_, ?_⟩
    · rw [Polynomial.IsRoot.def, heval]
      have hgeom_psi := hgeom psi
      nlinarith
    · intro x hx_pos hx_root
      rw [Polynomial.IsRoot.def] at hx_root
      rw [heval] at hx_root
      have hgeom_x := hgeom x
      have hx_eq : x ^ d = x ^ (d - 1) + 1 := by
        nlinarith
      have hx_sum_nonneg : 0 ≤ ∑ j : Fin d, x ^ j.val := by
        positivity
      have hx_pow_pos : 0 < x ^ (d - 1) := by
        positivity
      have hx_gt_one : 1 < x := by
        have hmul_eq : (x - 1) * (∑ j : Fin d, x ^ j.val) = x ^ (d - 1) := by
          nlinarith
        have hmul_pos : 0 < (x - 1) * (∑ j : Fin d, x ^ j.val) := by
          rw [hmul_eq]
          exact hx_pow_pos
        by_contra hx_not_gt
        have hx_sub_nonpos : x - 1 ≤ 0 := by
          linarith
        have hmul_nonpos : (x - 1) * (∑ j : Fin d, x ^ j.val) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hx_sub_nonpos hx_sum_nonneg
        linarith
      exact hpsi_unique x hx_gt_one hx_eq

@[blueprint "lem:sharp-growth-gives-general-bounds"
  (statement := /-- Let $d$ be positive, let $\psi$ be the sharp base for $d$, and let
    $a:\mathbb N\to\mathbb N$ be a positive non-decreasing integer sequence. If
    $a_n^{1/\psi^n}\to\infty$, then there exist real numbers $0<\eta<\tau$ such that the
    constant numerator sequence satisfies $1\le(n+1)^\eta$ for every $n$, and the all-ones
    weighted denominator window $a_n\cdots a_{n+d-1}$ is at least $(n+1)^{1+\tau}$ for all
    sufficiently large $n$. -/)
  (proof := /-- The first component of \cref{def:is-sharp-base} gives $\psi>1$. Choose
    $\eta=1$ and $\tau=2$. The standard polynomial-over-exponential limit gives, eventually,
    $(n+1)^3\le 2^n$ and $n\le\psi^n$. The convergence hypothesis in
    \cref{def:normalized-by} gives, eventually, $2\le a_n^{1/\psi^n}$. For every index where
    these three eventual bounds hold, raising the last inequality to the non-negative exponent
    $\psi^n d$ and using positivity from \cref{def:positive-nat-seq} gives
    $2^{\psi^n d}\le a_n^d$. Since $d\ge1$, the inequality $n\le\psi^n$ implies
    $2^n\le 2^{\psi^n d}$, and therefore $(n+1)^3\le a_n^d$. Finally, monotonicity of $a$
    makes every factor in the all-ones instance of \cref{def:weighted-window} beginning at
    $n$ at least $a_n$, so $a_n^d$ is at most that weighted window. The numerator bound is
    $1\le(n+1)^1$, which follows from $n+1\ge1$. -/)
  (title := /-- Sharp growth supplies the weighted polynomial hypotheses -/)
  (latexEnv := "lemma")]
lemma sharp_growth_gives_general_bounds
    {d : ℕ} {psi : ℝ} {a : ℕ → ℕ}
    (hd : 0 < d)
    (hpsi : is_sharp_base d psi)
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (hgrowth : Filter.Tendsto (fun n : ℕ => normalized_by psi a n) Filter.atTop Filter.atTop) :
    ∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
      (∀ n : ℕ, (1 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤
          weighted_window d (fun _ : Fin d => 1) a n) := by
  have hpsi_gt_one : 1 < psi := hpsi.1
  have hpsi_pos : 0 < psi := lt_trans zero_lt_one hpsi_gt_one
  have hpoly_small :
      ∀ᶠ n : ℕ in Filter.atTop,
        ((n : ℝ) ^ 3) / ((2 : ℝ) ^ n) ≤ (1 / 8 : ℝ) := by
    have ht := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)
    exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < (1 / 8 : ℝ)))
  have hpoly_eventual :
      ∀ᶠ n : ℕ in Filter.atTop,
        (((n + 1 : ℕ) : ℝ) ^ 3) ≤ (2 : ℝ) ^ n := by
    filter_upwards [hpoly_small, Filter.eventually_atTop.2 ⟨1, fun n hn => hn⟩] with n hsmall hn
    have hden_pos : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    have hn3_le : (n : ℝ) ^ 3 ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ n :=
      (div_le_iff₀ hden_pos).mp hsmall
    have h8n3_le : 8 * (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ n := by
      nlinarith
    have hn_real_ge_one : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn
    have hbase_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
        norm_num
      rw [hcast]
      nlinarith
    have hpow_le : (((n + 1 : ℕ) : ℝ) ^ 3) ≤ (2 * (n : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hbase_le 3
    calc
      (((n + 1 : ℕ) : ℝ) ^ 3) ≤ (2 * (n : ℝ)) ^ 3 := hpow_le
      _ = 8 * (n : ℝ) ^ 3 := by ring
      _ ≤ (2 : ℝ) ^ n := h8n3_le
  have hlinear_small :
      ∀ᶠ n : ℕ in Filter.atTop,
        (n : ℝ) / (psi ^ n) ≤ (1 : ℝ) := by
    have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) / psi ^ n) Filter.atTop (𝓝 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hpsi_gt_one
    exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < (1 : ℝ)))
  have hlinear_eventual :
      ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ≤ psi ^ n := by
    filter_upwards [hlinear_small] with n hsmall
    have hden_pos : 0 < psi ^ n := pow_pos hpsi_pos n
    simpa using (div_le_iff₀ hden_pos).mp hsmall
  have hnorm_eventual : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ normalized_by psi a n :=
    hgrowth.eventually_ge_atTop 2
  refine ⟨1, 2, by norm_num, by norm_num, ?_, ?_⟩
  · intro n
    have hbase : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos n
    simpa [Real.rpow_one] using hbase
  · filter_upwards [hpoly_eventual, hlinear_eventual, hnorm_eventual] with n hpoly hlinear hnorm
    have hd_nat : 1 ≤ d := Nat.succ_le_of_lt hd
    have hd_real : (1 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast hd_nat
    have hpsi_pow_nonneg : 0 ≤ psi ^ n := pow_nonneg (le_of_lt hpsi_pos) n
    have hexp_nonneg : 0 ≤ (psi ^ n) * (d : ℝ) :=
      mul_nonneg hpsi_pow_nonneg (by positivity)
    have hlin_d : (n : ℝ) ≤ (psi ^ n) * (d : ℝ) := by
      calc
        (n : ℝ) ≤ psi ^ n := hlinear
        _ = (psi ^ n) * 1 := by ring
        _ ≤ (psi ^ n) * (d : ℝ) := mul_le_mul_of_nonneg_left hd_real hpsi_pow_nonneg
    have htwo_exp_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((psi ^ n) * (d : ℝ)) := by
      have htwo_exp_le' : (2 : ℝ) ^ (n : ℝ) ≤ (2 : ℝ) ^ ((psi ^ n) * (d : ℝ)) :=
        (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 hlin_d
      simpa using htwo_exp_le'
    have ha_nonneg : 0 ≤ (a n : ℝ) := by
      exact_mod_cast Nat.zero_le (a n)
    have hnorm_pow_le :
        (2 : ℝ) ^ ((psi ^ n) * (d : ℝ)) ≤
          (normalized_by psi a n) ^ ((psi ^ n) * (d : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) hnorm hexp_nonneg
    have hpsi_pow_ne : psi ^ n ≠ 0 := pow_ne_zero n hpsi_pos.ne'
    have hnorm_pow_eq :
        (normalized_by psi a n) ^ ((psi ^ n) * (d : ℝ)) = (a n : ℝ) ^ d := by
      calc
        (normalized_by psi a n) ^ ((psi ^ n) * (d : ℝ)) =
            ((a n : ℝ) ^ ((psi ^ n)⁻¹ : ℝ)) ^ ((psi ^ n) * (d : ℝ)) := rfl
        _ = (a n : ℝ) ^ (((psi ^ n)⁻¹ : ℝ) * ((psi ^ n) * (d : ℝ))) := by
          rw [← Real.rpow_mul ha_nonneg]
        _ = (a n : ℝ) ^ (d : ℝ) := by
          congr 1
          field_simp [hpsi_pow_ne]
        _ = (a n : ℝ) ^ d := by
          rw [Real.rpow_natCast]
    have htwo_to_a : (2 : ℝ) ^ ((psi ^ n) * (d : ℝ)) ≤ (a n : ℝ) ^ d := by
      calc
        (2 : ℝ) ^ ((psi ^ n) * (d : ℝ)) ≤
            (normalized_by psi a n) ^ ((psi ^ n) * (d : ℝ)) := hnorm_pow_le
        _ = (a n : ℝ) ^ d := hnorm_pow_eq
    have hwindow_lower : (a n : ℝ) ^ d ≤ weighted_window d (fun _ : Fin d => 1) a n := by
      have hconst : (∏ _j : Fin d, (a n : ℝ)) = (a n : ℝ) ^ d := by
        simp
      rw [weighted_window, ← hconst]
      refine Finset.prod_le_prod ?_ ?_
      · intro j hj
        exact ha_nonneg
      · intro j hj
        have hnat : a n ≤ a (n + j.val) := ha_mono (Nat.le_add_right n j.val)
        have hreal : (a n : ℝ) ≤ (a (n + j.val) : ℝ) := by
          exact_mod_cast hnat
        simpa using hreal
    calc
      (((n + 1 : ℕ) : ℝ) ^ (1 + (2 : ℝ))) = (((n + 1 : ℕ) : ℝ) ^ (3 : ℕ)) := by
        norm_num
      _ ≤ (2 : ℝ) ^ n := hpoly
      _ ≤ (2 : ℝ) ^ ((psi ^ n) * (d : ℝ)) := htwo_exp_le
      _ ≤ (a n : ℝ) ^ d := htwo_to_a
      _ ≤ weighted_window d (fun _ : Fin d => 1) a n := hwindow_lower

@[blueprint "lem:sharp-irrationality-d-one-external"
  (statement := /-- Let $\psi\in\mathbb R$ and let $a:\mathbb N\to\mathbb N$ be a sequence
    of positive integers. Assume that $\psi$ is the sharp base for $d=1$, that $a$ is
    non-decreasing, and that $a_n^{1/\psi^n}\to\infty$. Then the length-one unweighted
    series $\operatorname{unweighted\_series}(1,a)$ is irrational. -/)
  (proof := /-- Apply \cref{lem:sharp-weights-are-one-fit-general} with $d=1$ to obtain
    the maximum-weight, last-weight, and root hypotheses for the all-ones weighted theorem.
    The limit hypothesis implies the corresponding normalized sequence is unbounded, while
    \cref{lem:sharp-growth-gives-general-bounds} supplies the numerator bound and the eventual
    polynomial denominator bound. Therefore
    \cref{lem:erdos1051-general-irrationality-eventual}, applied with numerator sequence
    identically $1$, proves irrationality of the all-ones weighted series. Finally,
    \cref{lem:weighted-series-ones-eq-unweighted} identifies that series with the length-one
    unweighted series. -/)
  (title := /-- The d=1 sharp irrationality case -/)
  (latexEnv := "lemma")]
lemma sharp_irrationality_d_one_external
    {psi : ℝ} {a : ℕ → ℕ}
    (hpsi : is_sharp_base 1 psi)
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (hgrowth : Filter.Tendsto (fun n : ℕ => normalized_by psi a n) Filter.atTop Filter.atTop) :
    Irrational (unweighted_series 1 a) := by
  have hd : 0 < (1 : ℕ) := by
    norm_num
  rcases sharp_weights_are_one_fit_general (d := 1) (psi := psi) hd hpsi with
    ⟨hW, hlast, hc⟩
  have hpoly_sharp : ∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
      (∀ n : ℕ, (1 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤
          weighted_window 1 (fun _ : Fin 1 => 1) a n) :=
    sharp_growth_gives_general_bounds (d := 1) (psi := psi) (a := a) hd hpsi ha_pos
      ha_mono hgrowth
  have hpoly : ∃ eta tau : ℝ, 0 < eta ∧ eta < tau ∧
      (∀ n : ℕ, ((1 : ℕ) : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (((n + 1 : ℕ) : ℝ) ^ (1 + tau)) ≤
          weighted_window 1 (fun _ : Fin 1 => 1) a n) := by
    simpa using hpoly_sharp
  have hb_pos : positive_nat_seq (fun _ : ℕ => 1) := by
    intro n
    norm_num
  have hunbounded : normalized_unbounded psi a := by
    intro A
    have h_event : ∀ᶠ n : ℕ in Filter.atTop, A < normalized_by psi a n :=
      hgrowth.eventually_gt_atTop A
    rcases Filter.eventually_atTop.1 h_event with ⟨N, hN⟩
    exact ⟨N, hN N le_rfl⟩
  have hweighted :
      Irrational (weighted_series 1 (fun _ : Fin 1 => 1) a (fun _ : ℕ => 1)) :=
    erdos1051_general_irrationality_eventual (d := 1) (W := 1)
      (w := fun _ : Fin 1 => 1) (a := a) (b := fun _ : ℕ => 1) (c := psi) hd hW hlast
      hc ha_pos hb_pos ha_mono hpoly hunbounded
  simpa [weighted_series_ones_eq_unweighted] using hweighted

@[blueprint "lem:sharp-irrationality-d-ge-two-from-general"
  (statement := /-- Let $d$ be a natural number with $2\le d$, let $\psi\in\mathbb R$, and
    let $a:\mathbb N\to\mathbb N$. Assume that $\psi>1$, that
    $\psi^d=\psi^{d-1}+1$, and that every real $\theta>1$ satisfying
    $\theta^d=\theta^{d-1}+1$ is equal to $\psi$. Assume also that $a_n>0$ for every
    $n$, that $a$ is non-decreasing, and that $a_n^{1/\psi^n}\to\infty$ as
    $n\to\infty$. Then
    $\sum_{n\ge0}(a_n a_{n+1}\cdots a_{n+d-1})^{-1}$ is irrational. -/)
  (proof := /-- Since $2\le d$, one has $0<d$. Apply
    \cref{lem:sharp-weights-are-one-fit-general} to the all-ones weight vector to obtain the
    maximum-weight, last-weight, and weighted-root hypotheses. The limit hypothesis implies
    the unbounded normalized-growth condition of \cref{def:normalized-unbounded}, and
    \cref{lem:sharp-growth-gives-general-bounds} supplies the numerator bound and the eventual
    all-ones denominator lower bound. Applying
    \cref{lem:erdos1051-general-irrationality-eventual} with numerator sequence identically
    $1$ gives irrationality of the weighted all-ones series. Finally,
    \cref{lem:weighted-series-ones-eq-unweighted} identifies that series with the unweighted
    reciprocal-window series. -/)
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
  have hd_pos : 0 < d := by
    omega
  rcases sharp_weights_are_one_fit_general (d := d) (psi := psi) hd_pos hpsi with
    ⟨hW, hlast, hroot⟩
  have hb_pos : positive_nat_seq (fun _ : ℕ => 1) := by
    intro n
    norm_num
  have hpoly :=
    sharp_growth_gives_general_bounds (d := d) (psi := psi) (a := a)
      hd_pos hpsi ha_pos ha_mono hgrowth
  have hgrowth_unbounded : normalized_unbounded psi a := by
    intro A
    have h_eventual : ∀ᶠ n : ℕ in Filter.atTop, A < normalized_by psi a n :=
      hgrowth.eventually_gt_atTop A
    rcases Filter.eventually_atTop.1 h_eventual with ⟨N, hN⟩
    exact ⟨N, hN N le_rfl⟩
  have hweighted : Irrational
      (weighted_series d (fun _ : Fin d => 1) a (fun _ : ℕ => 1)) :=
    erdos1051_general_irrationality_eventual (d := d) (W := 1)
      (w := fun _ : Fin d => 1) (a := a) (b := fun _ : ℕ => 1) (c := psi)
      hd_pos hW hlast hroot ha_pos hb_pos ha_mono (by simpa using hpoly) hgrowth_unbounded
  simpa [weighted_series_ones_eq_unweighted d a] using hweighted

@[blueprint "thm:erdos1051-sharp-irrationality"
  (statement := /-- Let $d$ be a positive natural number, let $\psi\in\mathbb R$, and let
    $a:\mathbb N\to\mathbb N$. Assume that $\psi>1$, that
    $\psi^d=\psi^{d-1}+1$, and that every real $\theta>1$ satisfying
    $\theta^d=\theta^{d-1}+1$ is equal to $\psi$. Assume also that $a_n>0$ for every
    $n$, that $a$ is non-decreasing, and that $a_n^{1/\psi^n}\to\infty$ as
    $n\to\infty$. Then $\sum_{n\ge0}1/(a_n\cdots a_{n+d-1})$ is irrational. -/)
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
  rcases d with _ | d
  · cases hd
  rcases d with _ | d
  · exact sharp_irrationality_d_one_external hpsi ha_pos ha_mono hgrowth
  · exact sharp_irrationality_d_ge_two_from_general (d := Nat.succ (Nat.succ d))
      (psi := psi) (a := a) (by omega) hpsi ha_pos ha_mono hgrowth

@[blueprint "lem:intervals-contain-rational"
  (statement := /-- For all real numbers $x<y$, there exists a rational number $q$ such that
    $x<q<y$. -/)
  (proof := /-- The density of $\mathbb Q$ in $\mathbb R$ gives, from the hypothesis
    $x<y$, a rational number $q$ satisfying $x<q<y$. -/)
  (title := /-- Rational point in an interval -/)
  (latexEnv := "lemma")]
lemma intervals_contain_rational {x y : ℝ} (hxy : x < y) :
    ∃ q : ℚ, x < (q : ℝ) ∧ (q : ℝ) < y := by
  exact exists_rat_btwn hxy

@[blueprint "lem:negative-interval-tail-control"
  (statement := /-- Let $d$ be positive, let $w:\operatorname{Fin}(d)\to\mathbb N$
    have positive last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be positive
    non-decreasing sequences such that $\beta_n\le\gamma_n$ for every $n$. If the
    reciprocal lower weighted windows are summable, the endpoint ratio
    $\beta_n/\gamma_n$ tends to zero, and the negative interval condition tends to
    infinity, then for every $\epsilon>0$ there is $N$ such that every positive integer
    sequence $a:\mathbb N\to\mathbb N$ satisfying $\beta_n\le a_n\le\gamma_n$ for every
    $n$ has $|T_N(a)|<\epsilon$, where $T_N(a)$ is the all-ones weighted tail after
    $N$. -/)
  (proof := /-- Put
    $f_n=(\operatorname{weighted\_window}_{d,w}(\beta,n))^{-1}$. The tail convergence
    theorem for infinite sums gives an index $N$ such that
    $|\sum_{m\ge0} f_{N+1+m}|<\epsilon$. Fix a positive integer sequence $a$ with
    $\beta_n\le a_n\le\gamma_n$ for every $n$. Positivity of $a$ and $\beta$ makes every
    weighted window in \cref{def:weighted-window} strictly positive. Since
    $\beta_{n+j}\le a_{n+j}$ and every weight is a natural number, each factor in the
    lower weighted window is at most the corresponding factor for $a$, and hence the
    reciprocal $a$-window term is bounded above by $f_n$. The summability hypothesis gives
    summability of the shifted lower tail, and the non-negative comparison test gives
    summability of the shifted all-ones tail in \cref{def:weighted-tail}. Monotonicity of
    infinite sums bounds the weighted tail for $a$ by the lower tail; non-negativity of the
    weighted tail then removes the absolute value and yields the required inequality. -/)
  (title := /-- Uniform tail control for negative intervals -/)
  (latexEnv := "lemma")]
lemma negative_interval_tail_control
    {d : ℕ} {w : Fin d → ℕ} {beta gamma : ℕ → ℕ}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : ℕ => (weighted_window d w beta n)⁻¹))
    (hsep : Filter.Tendsto
      (fun n : ℕ => (beta n : ℝ) / (gamma n : ℝ)) Filter.atTop (𝓝 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ,
        ∀ a : ℕ → ℕ,
          positive_nat_seq a →
          (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) →
            |weighted_tail d w a (fun _ : ℕ => 1) N| < epsilon := by
  intro epsilon hepsilon
  let f : ℕ → ℝ := fun n : ℕ => (weighted_window d w beta n)⁻¹
  have hlim : Filter.Tendsto (fun i : ℕ => ∑' k : ℕ, f (k + i)) Filter.atTop (𝓝 0) := by
    simpa [f] using tendsto_sum_nat_add f
  have hsmall_eventually : ∀ᶠ i in Filter.atTop, ‖∑' k : ℕ, f (k + i)‖ < epsilon :=
    (NormedAddCommGroup.tendsto_nhds_zero.mp hlim) epsilon hepsilon
  rcases Filter.eventually_atTop.1 hsmall_eventually with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro a ha_pos ha_bounds
  have hbeta_pos : positive_nat_seq beta := hadm.1
  have hwin_beta_pos : ∀ n : ℕ, 0 < weighted_window d w beta n := by
    intro n
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    have hpos : 0 < (beta (n + j.val) : ℝ) := by
      exact_mod_cast hbeta_pos (n + j.val)
    exact pow_pos hpos (w j)
  have hwin_a_pos : ∀ n : ℕ, 0 < weighted_window d w a n := by
    intro n
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    have hpos : 0 < (a (n + j.val) : ℝ) := by
      exact_mod_cast ha_pos (n + j.val)
    exact pow_pos hpos (w j)
  have hwin_le : ∀ n : ℕ, weighted_window d w beta n ≤ weighted_window d w a n := by
    intro n
    unfold weighted_window
    refine Finset.prod_le_prod ?_ ?_
    · intro j hj
      have hnonneg : 0 ≤ (beta (n + j.val) : ℝ) := by
        exact_mod_cast Nat.zero_le (beta (n + j.val))
      exact pow_nonneg hnonneg (w j)
    · intro j hj
      have hnonneg : 0 ≤ (beta (n + j.val) : ℝ) := by
        exact_mod_cast Nat.zero_le (beta (n + j.val))
      have hle : (beta (n + j.val) : ℝ) ≤ (a (n + j.val) : ℝ) := by
        exact_mod_cast (ha_bounds (n + j.val)).1
      exact pow_le_pow_left₀ hnonneg hle (w j)
  have hterm_nonneg :
      ∀ m : ℕ, 0 ≤ (1 : ℝ) / weighted_window d w a (N + 1 + m) := by
    intro m
    exact div_nonneg zero_le_one (le_of_lt (hwin_a_pos (N + 1 + m)))
  have hterm_le :
      ∀ m : ℕ,
        (1 : ℝ) / weighted_window d w a (N + 1 + m) ≤
          (weighted_window d w beta (N + 1 + m))⁻¹ := by
    intro m
    rw [one_div]
    exact (inv_le_inv₀ (hwin_a_pos (N + 1 + m)) (hwin_beta_pos (N + 1 + m))).2
      (hwin_le (N + 1 + m))
  have hsum_beta_tail :
      Summable (fun m : ℕ => (weighted_window d w beta (N + 1 + m))⁻¹) := by
    have hinj : Function.Injective (fun m : ℕ => N + 1 + m) := by
      intro x y hxy
      exact Nat.add_left_cancel hxy
    simpa [Function.comp_def] using hsum.comp_injective hinj
  have hsum_a_tail :
      Summable (fun m : ℕ => (1 : ℝ) / weighted_window d w a (N + 1 + m)) :=
    Summable.of_nonneg_of_le hterm_nonneg hterm_le hsum_beta_tail
  have htail_nonneg : 0 ≤ weighted_tail d w a (fun _ : ℕ => 1) N := by
    rw [weighted_tail]
    exact tsum_nonneg (fun m : ℕ => by simpa using hterm_nonneg m)
  have htail_le :
      weighted_tail d w a (fun _ : ℕ => 1) N ≤
        ∑' m : ℕ, (weighted_window d w beta (N + 1 + m))⁻¹ := by
    rw [weighted_tail]
    simpa using Summable.tsum_le_tsum hterm_le hsum_a_tail hsum_beta_tail
  have hsmallN : ‖∑' k : ℕ, f (k + (N + 1))‖ < epsilon :=
    hN (N + 1) (Nat.le_succ N)
  have hsmall_tail :
      |∑' m : ℕ, (weighted_window d w beta (N + 1 + m))⁻¹| < epsilon := by
    simpa [f, Real.norm_eq_abs, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hsmallN
  rw [abs_of_nonneg htail_nonneg]
  exact lt_of_le_of_lt htail_le (lt_of_le_of_lt (le_abs_self _) hsmall_tail)

@[blueprint "def:negative-completion-interval"
  (statement := /-- For a level $M$ and an auxiliary sequence $u$, the negative
    completion interval is the closed interval whose left endpoint is the finite all-ones
    weighted partial sum through $M$ formed from $u$, and whose length is bounded by the
    uniform lower-window tail computed from $\beta$. The ambient upper sequence $\gamma$
    is included among the parameters to record that this interval is attached to the
    admissible cylinder data $\beta_n\le a_n\le\gamma_n$. -/)
  (title := /-- Finite completion interval for the negative construction -/)
  (latexEnv := "definition")]
noncomputable def negative_completion_interval
    (d : ℕ) (w : Fin d → ℕ) (beta gamma : ℕ → ℕ) (M : ℕ) (u : ℕ → ℕ) : Set ℝ :=
  Set.Icc
    (∑ n ∈ Finset.range (M + 1), (1 : ℝ) / weighted_window d w u n)
    ((∑ n ∈ Finset.range (M + 1), (1 : ℝ) / weighted_window d w u n) +
      weighted_tail d w beta (fun _ : ℕ => 1) M)

@[blueprint "lem:negative-window-eq-of-agree-below"
  (statement := /-- Let $u,v:\mathbb N\to\mathbb N$ agree at every index below $N$.
    If the weighted window starting at $n$ uses only indices below $N$, equivalently
    $n+d\le N$, then the two weighted windows at $n$ are equal. -/)
  (proof := /-- Expand the product in \cref{def:weighted-window}. For each
    $j:\operatorname{Fin}(d)$, the inequality $j<d$ and the hypothesis $n+d\le N$
    imply $n+j<N$, so the corresponding factors for $u$ and $v$ are equal by the prefix
    agreement hypothesis. The finite products are therefore equal. -/)
  (title := /-- Window equality from prefix agreement -/)
  (latexEnv := "lemma")]
lemma negative_window_eq_of_agree_below
    {d : ℕ} {w : Fin d → ℕ} {u v : ℕ → ℕ} {N n : ℕ}
    (hagree : ∀ k : ℕ, k < N → u k = v k)
    (hn : n + d ≤ N) :
    weighted_window d w u n = weighted_window d w v n := by
  unfold weighted_window
  apply Finset.prod_congr rfl
  intro j hj
  have hidx : n + j.val < N := by
    have hjlt : j.val < d := j.isLt
    omega
  rw [hagree (n + j.val) hidx]

@[blueprint "lem:negative-finite-tail-le-weighted-tail"
  (statement := /-- Let $a$ be a positive integer sequence bounded below by a positive
    sequence $\beta$, and assume that the reciprocal weighted windows of $\beta$ are
    summable. Then every finite all-ones weighted tail of $a$ after $M$ is bounded above
    by the infinite all-ones weighted tail of $a$ after $M$. -/)
  (proof := /-- Positivity of $a$ makes all weighted windows in
    \cref{def:weighted-window} positive. Since $\beta_n\le a_n$ for every $n$ and all
    weights are natural numbers, the reciprocal $a$-window terms are bounded by the
    reciprocal $\beta$-window terms. The summability hypothesis and comparison give
    summability of the shifted $a$-tail. Reindex the finite interval tail as a range sum
    and compare this finite sum with the infinite sum defining \cref{def:weighted-tail}. -/)
  (title := /-- Finite tails are bounded by weighted tails -/)
  (latexEnv := "lemma")]
lemma negative_finite_tail_le_weighted_tail
    {d : ℕ} {w : Fin d → ℕ} {beta a : ℕ → ℕ}
    (hbeta_pos : positive_nat_seq beta)
    (ha_pos : positive_nat_seq a)
    (hbeta_le : ∀ n : ℕ, beta n ≤ a n)
    (hsum : Summable (fun n : ℕ => (weighted_window d w beta n)⁻¹)) :
    ∀ M N : ℕ,
      (∑ n ∈ Finset.Ico (M + 1) (N + 1),
          (1 : ℝ) / weighted_window d w a n) ≤
        weighted_tail d w a (fun _ : ℕ => 1) M := by
  intro M N
  have hwin_beta_pos : ∀ n : ℕ, 0 < weighted_window d w beta n := by
    intro n
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    have hpos : 0 < (beta (n + j.val) : ℝ) := by
      exact_mod_cast hbeta_pos (n + j.val)
    exact pow_pos hpos (w j)
  have hwin_a_pos : ∀ n : ℕ, 0 < weighted_window d w a n := by
    intro n
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    have hpos : 0 < (a (n + j.val) : ℝ) := by
      exact_mod_cast ha_pos (n + j.val)
    exact pow_pos hpos (w j)
  have hwin_le : ∀ n : ℕ, weighted_window d w beta n ≤ weighted_window d w a n := by
    intro n
    unfold weighted_window
    refine Finset.prod_le_prod ?_ ?_
    · intro j hj
      have hnonneg : 0 ≤ (beta (n + j.val) : ℝ) := by
        exact_mod_cast Nat.zero_le (beta (n + j.val))
      exact pow_nonneg hnonneg (w j)
    · intro j hj
      have hnonneg : 0 ≤ (beta (n + j.val) : ℝ) := by
        exact_mod_cast Nat.zero_le (beta (n + j.val))
      have hle : (beta (n + j.val) : ℝ) ≤ (a (n + j.val) : ℝ) := by
        exact_mod_cast hbeta_le (n + j.val)
      exact pow_le_pow_left₀ hnonneg hle (w j)
  have hterm_nonneg :
      ∀ m : ℕ, 0 ≤ (1 : ℝ) / weighted_window d w a (M + 1 + m) := by
    intro m
    exact div_nonneg zero_le_one (le_of_lt (hwin_a_pos (M + 1 + m)))
  have hterm_le :
      ∀ m : ℕ,
        (1 : ℝ) / weighted_window d w a (M + 1 + m) ≤
          (weighted_window d w beta (M + 1 + m))⁻¹ := by
    intro m
    rw [one_div]
    exact (inv_le_inv₀ (hwin_a_pos (M + 1 + m)) (hwin_beta_pos (M + 1 + m))).2
      (hwin_le (M + 1 + m))
  have hsum_beta_tail :
      Summable (fun m : ℕ => (weighted_window d w beta (M + 1 + m))⁻¹) := by
    have hinj : Function.Injective (fun m : ℕ => M + 1 + m) := by
      intro x y hxy
      exact Nat.add_left_cancel hxy
    simpa [Function.comp_def] using hsum.comp_injective hinj
  have hsum_a_tail :
      Summable (fun m : ℕ => (1 : ℝ) / weighted_window d w a (M + 1 + m)) :=
    Summable.of_nonneg_of_le hterm_nonneg hterm_le hsum_beta_tail
  have hfinite_reindex :
      (∑ n ∈ Finset.Ico (M + 1) (N + 1),
          (1 : ℝ) / weighted_window d w a n) =
        ∑ m ∈ Finset.range (N - M),
          (1 : ℝ) / weighted_window d w a (M + 1 + m) := by
    have hsub : N + 1 - (M + 1) = N - M := by
      omega
    simpa [hsub, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      Finset.sum_Ico_eq_sum_range
        (fun n : ℕ => (1 : ℝ) / weighted_window d w a n) (M + 1) (N + 1)
  rw [weighted_tail]
  exact hfinite_reindex.trans_le (by
    simpa using
      hsum_a_tail.sum_le_tsum (Finset.range (N - M))
        (fun m hm => hterm_nonneg m))

@[blueprint "lem:negative-partial-sum-difference-le-tail-abs"
  (statement := /-- Let $u$ and $v$ be positive integer sequences bounded below by
    $\beta$, and suppose that they agree below $N$. If $M+d\le N$, then the absolute
    difference of their finite all-ones weighted partial sums through $N$ is bounded by
    the sum of the absolute values of their all-ones weighted tails after $M$. -/)
  (proof := /-- Split each finite partial sum at $M+1$. The prefix sums are equal by
    \cref{lem:negative-window-eq-of-agree-below}, because every window starting at an
    index at most $M$ lies below $N$. The remaining difference is bounded by the two
    finite tails using the triangle inequality, and each finite tail is bounded by the
    corresponding infinite tail through \cref{lem:negative-finite-tail-le-weighted-tail}. -/)
  (title := /-- Partial-sum differences are controlled by tails -/)
  (latexEnv := "lemma")]
lemma negative_partial_sum_difference_le_tail_abs
    {d : ℕ} {w : Fin d → ℕ} {beta u v : ℕ → ℕ}
    (hbeta_pos : positive_nat_seq beta)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_beta : ∀ n : ℕ, beta n ≤ u n)
    (hv_beta : ∀ n : ℕ, beta n ≤ v n)
    (hsum : Summable (fun n : ℕ => (weighted_window d w beta n)⁻¹))
    {M N : ℕ}
    (hMN : M + d ≤ N)
    (hagree : ∀ n : ℕ, n < N → u n = v n) :
    |(∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w u n) -
        (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w v n)| ≤
      |weighted_tail d w u (fun _ : ℕ => 1) M| +
        |weighted_tail d w v (fun _ : ℕ => 1) M| := by
  let tu : ℕ → ℝ := fun n : ℕ => (1 : ℝ) / weighted_window d w u n
  let tv : ℕ → ℝ := fun n : ℕ => (1 : ℝ) / weighted_window d w v n
  have hwin_u_pos : ∀ n : ℕ, 0 < weighted_window d w u n := by
    intro n
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    have hpos : 0 < (u (n + j.val) : ℝ) := by
      exact_mod_cast hu_pos (n + j.val)
    exact pow_pos hpos (w j)
  have hwin_v_pos : ∀ n : ℕ, 0 < weighted_window d w v n := by
    intro n
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    have hpos : 0 < (v (n + j.val) : ℝ) := by
      exact_mod_cast hv_pos (n + j.val)
    exact pow_pos hpos (w j)
  have hMleN : M + 1 ≤ N + 1 := by
    omega
  have hsplit_u :
      (∑ n ∈ Finset.range (N + 1), tu n) =
        (∑ n ∈ Finset.range (M + 1), tu n) +
          ∑ n ∈ Finset.Ico (M + 1) (N + 1), tu n := by
    exact (Finset.sum_range_add_sum_Ico tu hMleN).symm
  have hsplit_v :
      (∑ n ∈ Finset.range (N + 1), tv n) =
        (∑ n ∈ Finset.range (M + 1), tv n) +
          ∑ n ∈ Finset.Ico (M + 1) (N + 1), tv n := by
    exact (Finset.sum_range_add_sum_Ico tv hMleN).symm
  have hprefix_eq :
      (∑ n ∈ Finset.range (M + 1), tu n) =
        ∑ n ∈ Finset.range (M + 1), tv n := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnlt : n < M + 1 := by
      simpa using Finset.mem_range.mp hn
    have hnd : n + d ≤ N := by
      omega
    have hwindow_eq : weighted_window d w u n = weighted_window d w v n :=
      negative_window_eq_of_agree_below (d := d) (w := w) (u := u) (v := v)
        (N := N) (n := n) hagree hnd
    dsimp [tu, tv]
    rw [hwindow_eq]
  have hfinite_u_nonneg :
      0 ≤ ∑ n ∈ Finset.Ico (M + 1) (N + 1), tu n := by
    refine Finset.sum_nonneg ?_
    intro n hn
    dsimp [tu]
    exact div_nonneg zero_le_one (le_of_lt (hwin_u_pos n))
  have hfinite_v_nonneg :
      0 ≤ ∑ n ∈ Finset.Ico (M + 1) (N + 1), tv n := by
    refine Finset.sum_nonneg ?_
    intro n hn
    dsimp [tv]
    exact div_nonneg zero_le_one (le_of_lt (hwin_v_pos n))
  have hfinite_u_le_abs :
      (∑ n ∈ Finset.Ico (M + 1) (N + 1), tu n) ≤
        |weighted_tail d w u (fun _ : ℕ => 1) M| := by
    have hle_tail :
        (∑ n ∈ Finset.Ico (M + 1) (N + 1), tu n) ≤
          weighted_tail d w u (fun _ : ℕ => 1) M := by
      simpa [tu] using
        negative_finite_tail_le_weighted_tail (d := d) (w := w) (beta := beta) (a := u)
          hbeta_pos hu_pos hu_beta hsum M N
    exact hle_tail.trans (le_abs_self _)
  have hfinite_v_le_abs :
      (∑ n ∈ Finset.Ico (M + 1) (N + 1), tv n) ≤
        |weighted_tail d w v (fun _ : ℕ => 1) M| := by
    have hle_tail :
        (∑ n ∈ Finset.Ico (M + 1) (N + 1), tv n) ≤
          weighted_tail d w v (fun _ : ℕ => 1) M := by
      simpa [tv] using
        negative_finite_tail_le_weighted_tail (d := d) (w := w) (beta := beta) (a := v)
          hbeta_pos hv_pos hv_beta hsum M N
    exact hle_tail.trans (le_abs_self _)
  calc
    |(∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w u n) -
        (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w v n)| =
        |(∑ n ∈ Finset.Ico (M + 1) (N + 1), tu n) -
          (∑ n ∈ Finset.Ico (M + 1) (N + 1), tv n)| := by
      dsimp [tu, tv] at hsplit_u hsplit_v hprefix_eq ⊢
      rw [hsplit_u, hsplit_v, hprefix_eq]
      ring_nf
    _ ≤ |∑ n ∈ Finset.Ico (M + 1) (N + 1), tu n| +
        |∑ n ∈ Finset.Ico (M + 1) (N + 1), tv n| := by
      simpa using
        abs_sub_le (∑ n ∈ Finset.Ico (M + 1) (N + 1), tu n) 0
          (∑ n ∈ Finset.Ico (M + 1) (N + 1), tv n)
    _ = (∑ n ∈ Finset.Ico (M + 1) (N + 1), tu n) +
        (∑ n ∈ Finset.Ico (M + 1) (N + 1), tv n) := by
      rw [abs_of_nonneg hfinite_u_nonneg, abs_of_nonneg hfinite_v_nonneg]
    _ ≤ |weighted_tail d w u (fun _ : ℕ => 1) M| +
        |weighted_tail d w v (fun _ : ℕ => 1) M| := by
      exact add_le_add hfinite_u_le_abs hfinite_v_le_abs

@[blueprint "lem:negative-finite-gap-control"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be positive non-decreasing
    sequences with $\beta_n\le\gamma_n$ for every $n$. Assume that the reciprocal weighted
    window sequence $(\operatorname{weighted\_window}(d,w,\beta,n))^{-1}$ is summable,
    that $\beta_n/\gamma_n\to0$, and that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to\infty$. Then for
    every $\epsilon>0$ there is $N_0$ such that, for every $N\ge N_0$ and every two
    positive integer sequences $u,v$ with $\beta_n\le u_n,v_n\le\gamma_n$ for all $n$ and
    $u_n=v_n$ for all $n<N$, either their level-$N$ negative completion intervals
    intersect, or the absolute difference of their finite weighted partial sums through
    $N$ is less than $\epsilon$. -/)
  (proof := /-- Apply \cref{lem:negative-interval-tail-control} with $\epsilon/2$ to
    obtain a uniform level $M$ at which every admissible all-ones weighted tail has
    absolute value less than $\epsilon/2$. Set $N_0=M+d$. If $N\ge N_0$ and $u,v$ agree
    below $N$, then \cref{lem:negative-partial-sum-difference-le-tail-abs} bounds the
    absolute difference of their finite weighted partial sums through $N$ by the two
    level-$M$ tails. Both tails are smaller than $\epsilon/2$, so the second alternative
    in the asserted disjunction holds. -/)
  (title := /-- Finite gap control for negative completion intervals -/)
  (latexEnv := "lemma")]
lemma negative_finite_gap_control
    {d : ℕ} {w : Fin d → ℕ} {beta gamma : ℕ → ℕ}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : ℕ => (weighted_window d w beta n)⁻¹))
    (hsep : Filter.Tendsto
      (fun n : ℕ => (beta n : ℝ) / (gamma n : ℝ)) Filter.atTop (𝓝 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N0 : ℕ,
        ∀ N : ℕ, N0 ≤ N →
          ∀ u v : ℕ → ℕ,
            positive_nat_seq u →
            positive_nat_seq v →
            (∀ n : ℕ, beta n ≤ u n ∧ u n ≤ gamma n) →
            (∀ n : ℕ, beta n ≤ v n ∧ v n ≤ gamma n) →
            (∀ n : ℕ, n < N → u n = v n) →
              (∃ t : ℝ,
                t ∈ negative_completion_interval d w beta gamma N u ∧
                t ∈ negative_completion_interval d w beta gamma N v) ∨
              |(∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w u n) -
                  (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w v n)| <
                epsilon := by
  intro epsilon hepsilon
  have hhalf : 0 < epsilon / 2 := by
    linarith
  rcases negative_interval_tail_control (d := d) (w := w) (beta := beta) (gamma := gamma)
      hd hlast hadm hsum hsep hcond (epsilon / 2) hhalf with ⟨M, hM⟩
  refine ⟨M + d, ?_⟩
  intro N hN u v hu_pos hv_pos hu_bounds hv_bounds hagree
  right
  have hdiff_le :
      |(∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w u n) -
          (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w v n)| ≤
        |weighted_tail d w u (fun _ : ℕ => 1) M| +
          |weighted_tail d w v (fun _ : ℕ => 1) M| :=
    negative_partial_sum_difference_le_tail_abs (d := d) (w := w) (beta := beta)
      (u := u) (v := v) hadm.1 hu_pos hv_pos (fun n : ℕ => (hu_bounds n).1)
      (fun n : ℕ => (hv_bounds n).1) hsum hN hagree
  have hu_tail : |weighted_tail d w u (fun _ : ℕ => 1) M| < epsilon / 2 :=
    hM u hu_pos hu_bounds
  have hv_tail : |weighted_tail d w v (fun _ : ℕ => 1) M| < epsilon / 2 :=
    hM v hv_pos hv_bounds
  linarith

@[blueprint "lem:negative-admissible-cylinder-cover"
  (statement := /-- Let $\beta_n\le\gamma_n$ be admissible integer intervals. For every
    finite level $N$, there is a set $U_N\subseteq\mathbb R$ consisting exactly of the
    points lying in a level-$N$ negative-completion interval attached to some positive
    sequence $a$ satisfying $\beta_n\le a_n\le\gamma_n$ for every $n$. There is also a
    finite set $F$ of auxiliary sequences such that every $u\in F$ is positive and
    satisfies $\beta_n\le u_n\le\gamma_n$ for every $n$, every such sequence $a$ has some
    $u\in F$ agreeing with it at all indices $n<N+d$, and the level-$N$
    negative-completion intervals attached to members of $F$ cover $U_N$. -/)
  (proof := /-- Fix $N$. Let $P_N$ be the finite set of functions on
    $\operatorname{Fin}(N+d)$ whose value at $i$ lies in
    $[\beta_i,\gamma_i]$, and extend each such prefix by setting all later coordinates
    equal to $\beta$. By \cref{def:interval-admissible}, every extension is positive and
    satisfies $\beta_n\le u_n\le\gamma_n$ for every $n$; let $F$ be the finite image of
    this extension map. Define $U_N$ by the displayed comprehension in terms of
    \cref{def:negative-completion-interval}. If $a$ is any positive sequence satisfying
    $\beta_n\le a_n\le\gamma_n$, its restriction to $\operatorname{Fin}(N+d)$ belongs to
    $P_N$, and the corresponding extension $u\in F$ agrees with $a$ for every
    $n<N+d$. Finally, if $z\in U_N$, choose such an $a$ with
    $z$ in its level-$N$ completion interval. For every summation index $n\le N$ we have
    $n+d\le N+d$, so \cref{lem:negative-window-eq-of-agree-below} identifies the weighted
    windows for $u$ and $a$. The finite partial sums in
    \cref{def:negative-completion-interval} are therefore equal, and the tail term depends
    only on $\beta$, hence $z$ lies in the level-$N$ completion interval attached to $u$. -/)
  (title := /-- Finite admissible-cylinder cover for negative completions -/)
  (latexEnv := "lemma")]
lemma negative_admissible_cylinder_cover
    {d : ℕ} {w : Fin d → ℕ} {beta gamma : ℕ → ℕ}
    (hadm : interval_admissible beta gamma) :
    ∀ N : ℕ,
      ∃ U : Set ℝ,
        (∀ z : ℝ, z ∈ U ↔
          ∃ a : ℕ → ℕ,
            positive_nat_seq a ∧
            (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
            z ∈ negative_completion_interval d w beta gamma N a) ∧
        ∃ F : Finset (ℕ → ℕ),
          (∀ u : ℕ → ℕ, u ∈ F →
            positive_nat_seq u ∧
            (∀ n : ℕ, beta n ≤ u n ∧ u n ≤ gamma n)) ∧
          (∀ a : ℕ → ℕ,
            positive_nat_seq a →
            (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) →
              ∃ u : ℕ → ℕ,
                u ∈ F ∧ (∀ n : ℕ, n < N + d → u n = a n)) ∧
          ∀ z : ℝ, z ∈ U →
            ∃ u : ℕ → ℕ,
              u ∈ F ∧ z ∈ negative_completion_interval d w beta gamma N u := by
  classical
  intro N
  have hbeta_pos : ∀ n : ℕ, 0 < beta n := hadm.1
  have hbounds : ∀ n : ℕ, beta n ≤ gamma n := hadm.2.2.2.2
  let prefixes : Finset (Fin (N + d) → ℕ) :=
    Fintype.piFinset (fun i : Fin (N + d) => Finset.Icc (beta i.val) (gamma i.val))
  let extend : (Fin (N + d) → ℕ) → ℕ → ℕ := fun p n =>
    if h : n < N + d then p ⟨n, h⟩ else beta n
  let U : Set ℝ :=
    {z : ℝ |
      ∃ a : ℕ → ℕ,
        positive_nat_seq a ∧
        (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
        z ∈ negative_completion_interval d w beta gamma N a}
  let F : Finset (ℕ → ℕ) := prefixes.image extend
  have prefix_bounds :
      ∀ {p : Fin (N + d) → ℕ}, p ∈ prefixes →
        ∀ i : Fin (N + d), beta i.val ≤ p i ∧ p i ≤ gamma i.val := by
    intro p hp i
    have hp' :
        ∀ i : Fin (N + d), p i ∈ Finset.Icc (beta i.val) (gamma i.val) := by
      simpa [prefixes] using hp
    exact Finset.mem_Icc.mp (hp' i)
  have hF_adm :
      ∀ u : ℕ → ℕ, u ∈ F →
        positive_nat_seq u ∧
        (∀ n : ℕ, beta n ≤ u n ∧ u n ≤ gamma n) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    constructor
    · intro n
      by_cases hn : n < N + d
      · have hp_bounds := prefix_bounds hp ⟨n, hn⟩
        have hpos : 0 < p ⟨n, hn⟩ := lt_of_lt_of_le (hbeta_pos n) hp_bounds.1
        simpa [extend, hn] using hpos
      · simpa [extend, hn] using hbeta_pos n
    · intro n
      by_cases hn : n < N + d
      · have hp_bounds := prefix_bounds hp ⟨n, hn⟩
        simpa [extend, hn] using hp_bounds
      · have hb : beta n ≤ beta n ∧ beta n ≤ gamma n := ⟨le_rfl, hbounds n⟩
        simpa [extend, hn] using hb
  have hrep :
      ∀ a : ℕ → ℕ,
        positive_nat_seq a →
        (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) →
          ∃ u : ℕ → ℕ,
            u ∈ F ∧ (∀ n : ℕ, n < N + d → u n = a n) := by
    intro a ha_pos ha_bounds
    let p : Fin (N + d) → ℕ := fun i => a i.val
    have hp : p ∈ prefixes := by
      have hp' :
          ∀ i : Fin (N + d), p i ∈ Finset.Icc (beta i.val) (gamma i.val) := by
        intro i
        exact Finset.mem_Icc.mpr (ha_bounds i.val)
      simpa [prefixes] using hp'
    refine ⟨extend p, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    · intro n hn
      simp [extend, hn, p]
  have hcover :
      ∀ z : ℝ, z ∈ U →
        ∃ u : ℕ → ℕ,
          u ∈ F ∧ z ∈ negative_completion_interval d w beta gamma N u := by
    intro z hz
    rcases hz with ⟨a, ha_pos, ha_bounds, hz_interval⟩
    rcases hrep a ha_pos ha_bounds with ⟨u, huF, hu_agree⟩
    refine ⟨u, huF, ?_⟩
    have hsum :
        (∑ n ∈ Finset.range (N + 1), (weighted_window d w u n)⁻¹) =
          (∑ n ∈ Finset.range (N + 1), (weighted_window d w a n)⁻¹) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnlt : n < N + 1 := by
        simpa [Finset.mem_range] using hn
      have hnle : n + d ≤ N + d := by
        omega
      have hwin : weighted_window d w u n = weighted_window d w a n :=
        negative_window_eq_of_agree_below (d := d) (w := w) (u := u) (v := a)
          (N := N + d) (n := n) hu_agree hnle
      rw [hwin]
    simpa [negative_completion_interval, one_div, hsum] using hz_interval
  refine ⟨U, ?_, F, hF_adm, hrep, hcover⟩
  intro z
  rfl

@[blueprint "lem:negative-admissible-prefix-grid-path"
  (statement := /-- Let $d\in\mathbb N$, and let
    $\beta,\gamma:\mathbb N\to\mathbb N$ be interval-admissible. For every
    $N\in\mathbb N$ there is a finite set $G_N$ of sequences
    $\mathbb N\to\mathbb N$ such that every $u\in G_N$ is positive and satisfies
    $\beta_n\le u_n\le\gamma_n$ for all $n$. For every positive sequence $a$ with
    $\beta_n\le a_n\le\gamma_n$ for all $n$, some $u\in G_N$ satisfies
    $u_n=a_n$ for every $n<N+d$. Finally, for any $u,v\in G_N$ there are
    $r\in\mathbb N$ and a chain $c_0,\ldots,c_r$ in $G_N$ with $c_0=u$ and
    $c_r=v$ such that, for each $m<r$, there is a coordinate $k<N+d$ for which
    the two values $c_m(k)$ and $c_{m+1}(k)$ differ by one, while
    $c_{m+1}(n)=c_m(n)$ for every $n<N+d$ with $n\ne k$. -/)
  (proof := /-- Form the finite product of the integer intervals
    $[\beta_i,\gamma_i]$ over $i<N+d$, and extend each prefix to an infinite sequence by
    using the lower endpoint $\beta$ after the prefix. By
    \cref{def:positive-nat-seq, def:interval-admissible}, every extension is positive and
    satisfies the coordinatewise bounds, and every admissible positive sequence is
    represented by its finite prefix. For connectivity, put the sum of the coordinatewise
    natural-number distances on two prefixes. Strong induction on this sum shows that if
    two prefixes differ, one may choose a differing coordinate and move it by one unit
    toward the target prefix; the new prefix remains in the same interval product and has
    strictly smaller distance sum. Prepending this one-step move to the inductively
    obtained path gives a finite chain in which each consecutive pair has exactly the
    asserted one-coordinate adjacency. -/)
  (title := /-- Connectivity of the finite admissible prefix grid -/)
  (latexEnv := "lemma")]
lemma negative_admissible_prefix_grid_path
    {d : Nat} {beta gamma : Nat -> Nat}
    (hadm : interval_admissible beta gamma) :
    forall N : Nat,
      exists G : Set (Nat -> Nat),
        Set.Finite G /\
        (forall u : Nat -> Nat, G u ->
          positive_nat_seq u /\
          (forall n : Nat, beta n <= u n /\ u n <= gamma n)) /\
        (forall a : Nat -> Nat,
          positive_nat_seq a ->
          (forall n : Nat, beta n <= a n /\ a n <= gamma n) ->
            exists u : Nat -> Nat,
              G u /\ (forall n : Nat, n < N + d -> u n = a n)) /\
        forall u : Nat -> Nat, G u ->
          forall v : Nat -> Nat, G v ->
            exists r : Nat,
              exists chain : Nat -> Nat -> Nat,
                chain 0 = u /\
                chain r = v /\
                (forall m : Nat, m <= r -> G (chain m)) /\
                forall m : Nat, m < r ->
                  exists k : Nat,
                    k < N + d /\
                    ((chain m k + 1 = chain (m + 1) k) \/
                      (chain (m + 1) k + 1 = chain m k)) /\
                    forall n : Nat, n < N + d -> Not (n = k) ->
                      chain (m + 1) n = chain m n := by
  classical
  intro N
  let L : ℕ := N + d
  have hbeta_pos : ∀ n : ℕ, 0 < beta n := hadm.1
  have hbounds : ∀ n : ℕ, beta n ≤ gamma n := hadm.2.2.2.2
  let prefixes : Finset (Fin L → ℕ) :=
    Fintype.piFinset (fun i : Fin L => Finset.Icc (beta i.val) (gamma i.val))
  let extend : (Fin L → ℕ) → ℕ → ℕ := fun p n =>
    if h : n < L then p ⟨n, h⟩ else beta n
  let F : Finset (ℕ → ℕ) := prefixes.image extend
  let G : Set (ℕ → ℕ) := {u | u ∈ F}
  have prefix_bounds :
      ∀ {p : Fin L → ℕ}, p ∈ prefixes →
        ∀ i : Fin L, beta i.val ≤ p i ∧ p i ≤ gamma i.val := by
    intro p hp i
    have hp' : ∀ i : Fin L, p i ∈ Finset.Icc (beta i.val) (gamma i.val) := by
      simpa [prefixes] using hp
    exact Finset.mem_Icc.mp (hp' i)
  let AdjPrefix (p q : Fin L → ℕ) : Prop :=
    ∃ k : Fin L,
      ((p k + 1 = q k) ∨ (q k + 1 = p k)) ∧
      ∀ n : Fin L, n ≠ k → q n = p n
  let PrefixPath (p q : Fin L → ℕ) : Prop :=
    ∃ r : ℕ,
      ∃ chain : ℕ → Fin L → ℕ,
        chain 0 = p ∧
        chain r = q ∧
        (∀ m : ℕ, m ≤ r → chain m ∈ prefixes) ∧
        ∀ m : ℕ, m < r → AdjPrefix (chain m) (chain (m + 1))
  have prefix_path_refl : ∀ {p : Fin L → ℕ}, p ∈ prefixes → PrefixPath p p := by
    intro p hp
    refine ⟨0, fun _ => p, rfl, rfl, ?_, ?_⟩
    · intro m hm
      exact hp
    · intro m hm
      omega
  have prefix_path_cons :
      ∀ {p p' q : Fin L → ℕ},
        p ∈ prefixes → AdjPrefix p p' → PrefixPath p' q → PrefixPath p q := by
    intro p p' q hp hadj hpath
    rcases hpath with ⟨r, chain, h0, hr, hmem, hstep⟩
    refine ⟨r + 1, fun m => if m = 0 then p else chain (m - 1), ?_, ?_, ?_, ?_⟩
    · simp
    · have hne : r + 1 ≠ 0 := by omega
      have hsub : (r + 1) - 1 = r := by omega
      simpa [hne, hsub] using hr
    · intro m hm
      by_cases hm0 : m = 0
      · simpa [hm0] using hp
      · have hm' : m - 1 ≤ r := by omega
        simpa [hm0] using hmem (m - 1) hm'
    · intro m hm
      by_cases hm0 : m = 0
      · subst m
        simpa [h0] using hadj
      · have hlt : m - 1 < r := by omega
        have hsucc_ne : m + 1 ≠ 0 := by omega
        have hsub_succ : (m - 1) + 1 = m := by omega
        have hnext_sub : (m + 1) - 1 = m := by omega
        simpa [hm0, hsucc_ne, hsub_succ, hnext_sub] using hstep (m - 1) hlt
  let dist (p q : Fin L → ℕ) : ℕ := ∑ i : Fin L, Nat.dist (p i) (q i)
  have prefix_connected :
      ∀ p q : Fin L → ℕ, p ∈ prefixes → q ∈ prefixes → PrefixPath p q := by
    intro p q hp hq
    refine (Nat.strong_induction_on
      (p := fun M => ∀ p q : Fin L → ℕ,
        p ∈ prefixes → q ∈ prefixes → dist p q = M → PrefixPath p q)
      (dist p q) ?_) p q hp hq rfl
    intro M ih p q hp hq hdist
    by_cases hpq : p = q
    · subst q
      exact prefix_path_refl hp
    · have hk_exists : ∃ k : Fin L, p k ≠ q k := by
        by_contra h
        apply hpq
        funext i
        by_contra hi
        exact h ⟨i, hi⟩
      rcases hk_exists with ⟨k, hkneq⟩
      by_cases hlt : p k < q k
      · let p' : Fin L → ℕ := Function.update p k (p k + 1)
        have hp' : p' ∈ prefixes := by
          have hp_all : ∀ i : Fin L, p' i ∈ Finset.Icc (beta i.val) (gamma i.val) := by
            intro i
            by_cases hik : i = k
            · subst i
              have hp_bound := prefix_bounds hp k
              have hq_bound := prefix_bounds hq k
              have hmem : p k + 1 ∈ Finset.Icc (beta k.val) (gamma k.val) := by
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              simpa [p', Function.update] using hmem
            · have hsame : p' i = p i := by
                simp [p', hik]
              have hmem : p i ∈ Finset.Icc (beta i.val) (gamma i.val) := by
                exact Finset.mem_Icc.mpr (prefix_bounds hp i)
              simpa [hsame] using hmem
          simpa [prefixes] using hp_all
        have hadj : AdjPrefix p p' := by
          refine ⟨k, ?_, ?_⟩
          · left
            simp [p']
          · intro n hn
            simp [p', hn]
        have hdist_lt : dist p' q < M := by
          rw [← hdist]
          apply Finset.sum_lt_sum
          · intro i hi
            by_cases hik : i = k
            · subst i
              have hle_old : p k ≤ q k := Nat.le_of_lt hlt
              have hle_new : p k + 1 ≤ q k := by omega
              have hdist_new : Nat.dist (p k + 1) (q k) = q k - (p k + 1) :=
                Nat.dist_eq_sub_of_le hle_new
              have hdist_old : Nat.dist (p k) (q k) = q k - p k :=
                Nat.dist_eq_sub_of_le hle_old
              simp [p', hdist_new, hdist_old]
              omega
            · have hsame : p' i = p i := by
                simp [p', hik]
              simp [hsame]
          · refine ⟨k, Finset.mem_univ k, ?_⟩
            have hle_old : p k ≤ q k := Nat.le_of_lt hlt
            have hle_new : p k + 1 ≤ q k := by omega
            have hdist_new : Nat.dist (p k + 1) (q k) = q k - (p k + 1) :=
              Nat.dist_eq_sub_of_le hle_new
            have hdist_old : Nat.dist (p k) (q k) = q k - p k :=
              Nat.dist_eq_sub_of_le hle_old
            simp [p', hdist_new, hdist_old]
            omega
        exact prefix_path_cons hp hadj (ih (dist p' q) hdist_lt p' q hp' hq rfl)
      · have hq_lt : q k < p k := by
          have hle : q k ≤ p k := Nat.le_of_not_gt hlt
          exact lt_of_le_of_ne hle (fun h => hkneq h.symm)
        let p' : Fin L → ℕ := Function.update p k (p k - 1)
        have hp' : p' ∈ prefixes := by
          have hp_all : ∀ i : Fin L, p' i ∈ Finset.Icc (beta i.val) (gamma i.val) := by
            intro i
            by_cases hik : i = k
            · subst i
              have hp_bound := prefix_bounds hp k
              have hq_bound := prefix_bounds hq k
              have hmem : p k - 1 ∈ Finset.Icc (beta k.val) (gamma k.val) := by
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              simpa [p', Function.update] using hmem
            · have hsame : p' i = p i := by
                simp [p', hik]
              have hmem : p i ∈ Finset.Icc (beta i.val) (gamma i.val) := by
                exact Finset.mem_Icc.mpr (prefix_bounds hp i)
              simpa [hsame] using hmem
          simpa [prefixes] using hp_all
        have hadj : AdjPrefix p p' := by
          refine ⟨k, ?_, ?_⟩
          · right
            have hpos : 0 < p k := by omega
            simp [p']
            omega
          · intro n hn
            simp [p', hn]
        have hdist_lt : dist p' q < M := by
          rw [← hdist]
          apply Finset.sum_lt_sum
          · intro i hi
            by_cases hik : i = k
            · subst i
              have hle_old : q k ≤ p k := le_of_lt hq_lt
              have hle_new : q k ≤ p k - 1 := by omega
              have hdist_new : Nat.dist (p k - 1) (q k) = (p k - 1) - q k := by
                rw [Nat.dist_comm]
                exact Nat.dist_eq_sub_of_le hle_new
              have hdist_old : Nat.dist (p k) (q k) = p k - q k := by
                rw [Nat.dist_comm]
                exact Nat.dist_eq_sub_of_le hle_old
              simp [p', hdist_new, hdist_old]
              omega
            · have hsame : p' i = p i := by
                simp [p', hik]
              simp [hsame]
          · refine ⟨k, Finset.mem_univ k, ?_⟩
            have hle_old : q k ≤ p k := le_of_lt hq_lt
            have hle_new : q k ≤ p k - 1 := by omega
            have hdist_new : Nat.dist (p k - 1) (q k) = (p k - 1) - q k := by
              rw [Nat.dist_comm]
              exact Nat.dist_eq_sub_of_le hle_new
            have hdist_old : Nat.dist (p k) (q k) = p k - q k := by
              rw [Nat.dist_comm]
              exact Nat.dist_eq_sub_of_le hle_old
            simp [p', hdist_new, hdist_old]
            omega
        exact prefix_path_cons hp hadj (ih (dist p' q) hdist_lt p' q hp' hq rfl)
  have hF_adm :
      ∀ u : ℕ → ℕ, G u →
        positive_nat_seq u ∧
        (∀ n : ℕ, beta n ≤ u n ∧ u n ≤ gamma n) := by
    intro u hu
    have huF : u ∈ F := by simpa [G] using hu
    rcases Finset.mem_image.mp huF with ⟨p, hp, rfl⟩
    constructor
    · intro n
      by_cases hn : n < L
      · have hp_bounds := prefix_bounds hp ⟨n, hn⟩
        have hpos : 0 < p ⟨n, hn⟩ := lt_of_lt_of_le (hbeta_pos n) hp_bounds.1
        simpa [extend, hn] using hpos
      · simpa [extend, hn] using hbeta_pos n
    · intro n
      by_cases hn : n < L
      · have hp_bounds := prefix_bounds hp ⟨n, hn⟩
        simpa [extend, hn] using hp_bounds
      · have hb : beta n ≤ beta n ∧ beta n ≤ gamma n := ⟨le_rfl, hbounds n⟩
        simpa [extend, hn] using hb
  have hrep :
      ∀ a : ℕ → ℕ,
        positive_nat_seq a →
        (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) →
          ∃ u : ℕ → ℕ,
            G u ∧ (∀ n : ℕ, n < N + d → u n = a n) := by
    intro a ha_pos ha_bounds
    let p : Fin L → ℕ := fun i => a i.val
    have hp : p ∈ prefixes := by
      have hp' : ∀ i : Fin L, p i ∈ Finset.Icc (beta i.val) (gamma i.val) := by
        intro i
        exact Finset.mem_Icc.mpr (ha_bounds i.val)
      simpa [prefixes] using hp'
    refine ⟨extend p, ?_, ?_⟩
    · have hmem : extend p ∈ F := Finset.mem_image.mpr ⟨p, hp, rfl⟩
      simpa [G] using hmem
    · intro n hn
      have hnL : n < L := by simpa [L] using hn
      simp [extend, hnL, p]
  have hpath :
      ∀ u : ℕ → ℕ, G u →
        ∀ v : ℕ → ℕ, G v →
          ∃ r : ℕ,
            ∃ chain : ℕ → ℕ → ℕ,
              chain 0 = u ∧
              chain r = v ∧
              (∀ m : ℕ, m ≤ r → G (chain m)) ∧
              ∀ m : ℕ, m < r →
                ∃ k : ℕ,
                  k < N + d ∧
                  ((chain m k + 1 = chain (m + 1) k) ∨
                    (chain (m + 1) k + 1 = chain m k)) ∧
                  ∀ n : ℕ, n < N + d → Not (n = k) →
                    chain (m + 1) n = chain m n := by
    intro u hu v hv
    have huF : u ∈ F := by simpa [G] using hu
    have hvF : v ∈ F := by simpa [G] using hv
    rcases Finset.mem_image.mp huF with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hvF with ⟨q, hq, rfl⟩
    rcases prefix_connected p q hp hq with ⟨r, chain, h0, hr, hmem, hstep⟩
    refine ⟨r, fun m => extend (chain m), ?_, ?_, ?_, ?_⟩
    · simpa [h0]
    · simpa [hr]
    · intro m hm
      have hmemF : extend (chain m) ∈ F := Finset.mem_image.mpr ⟨chain m, hmem m hm, rfl⟩
      simpa [G] using hmemF
    · intro m hm
      rcases hstep m hm with ⟨k, hkstep, hksame⟩
      refine ⟨k.val, ?_, ?_, ?_⟩
      · simpa [L] using k.isLt
      · simpa [extend, k.isLt] using hkstep
      · intro n hn hnk
        have hnL : n < L := by simpa [L] using hn
        have hfin_ne : (⟨n, hnL⟩ : Fin L) ≠ k := by
          intro h
          apply hnk
          exact Fin.ext_iff.mp h
        have hsame := hksame ⟨n, hnL⟩ hfin_ne
        simpa [extend, hnL] using hsame
  refine ⟨G, ?_, hF_adm, hrep, hpath⟩
  simpa [G] using (Finset.finite_toSet F)

@[blueprint "lem:negative-admissible-completion-band-path"
  (statement := /-- Let $d\in\mathbb N$, let
    $\beta,\gamma:\mathbb N\to\mathbb N$, and assume that the interval
    $(\beta,\gamma)$ is admissible. For every $N\in\mathbb N$ there is a finite set
    $G_N\subseteq(\mathbb N\to\mathbb N)$ with the following properties. If
    $u\in G_N$, then $u$ is a positive natural-number sequence,
    $\beta_n\le u_n\le\gamma_n$ for every $n$, and $u_n=\beta_n$ for every $n<N$.
    If $a:\mathbb N\to\mathbb N$ is positive, satisfies
    $\beta_n\le a_n\le\gamma_n$ for every $n$, and satisfies $a_n=\beta_n$ for every
    $n<N$, then there is $u\in G_N$ such that $u_n=a_n$ for every $n<N+d$. Finally,
    if $u,v\in G_N$, then there are $r\in\mathbb N$ and a chain
    $c:\mathbb N\to(\mathbb N\to\mathbb N)$ with $c_0=u$, $c_r=v$, and
    $c_m\in G_N$ for every $m\le r$, such that for every $m<r$ there is
    $k\in\mathbb N$ with $N\le k<N+d$, the values $c_m(k)$ and $c_{m+1}(k)$ differ
    by one, and $c_{m+1}(n)=c_m(n)$ for every $n<N+d$ with $n\ne k$. -/)
  (proof := /-- Fix $N$ and put $L=N+d$. First record from
    \cref{lem:negative-admissible-prefix-grid-path} the existence of a finite ambient
    prefix grid at level $N$. By \cref{def:interval-admissible}, $\beta$ is positive
    and $\beta_n\le\gamma_n$ for every $n$. For each coordinate $i<L$, take the finite
    set $\{\beta_i\}$ when $i<N$ and the interval
    $[\beta_i,\gamma_i]$ otherwise, and let $G_N$ be the image of the finite product
    under the extension that equals the chosen prefix below $L$ and equals $\beta$ from
    $L$ onward. By \cref{def:positive-nat-seq}, every such extension is positive; its
    coordinatewise bounds follow from product membership below $L$ and from
    $\beta_n\le\gamma_n$ above $L$, and the singleton coordinates give
    $u_n=\beta_n$ for $n<N$. If a positive bounded sequence agrees with $\beta$ below
    $N$, its length-$L$ prefix belongs to the finite product, so its extension lies in
    $G_N$ and agrees with the sequence below $N+d$. For connectivity, define adjacency
    of finite prefixes by changing one coordinate $k$ with $N\le k<L$ by one unit and
    leaving all other coordinates fixed. Strong induction on
    $\sum_{i<L}\operatorname{dist}(p_i,q_i)$ gives a path between any two prefixes in
    the product: if $p\ne q$, choose a coordinate where they differ; it cannot satisfy
    $i<N$, because both prefixes are then forced to equal $\beta_i$. Moving that
    coordinate one step toward the target remains in the appropriate interval, gives one
    admissible adjacency step, and strictly decreases the distance sum. Extending the
    prefixes in this finite path gives the required chain in $G_N$. -/)
  (title := /-- Connectivity of the admissible completion band -/)
  (latexEnv := "lemma")]
lemma negative_admissible_completion_band_path
    {d : Nat} {beta gamma : Nat -> Nat}
    (hadm : interval_admissible beta gamma) :
    forall N : Nat,
      exists G : Set (Nat -> Nat),
        Set.Finite G /\
        (forall u : Nat -> Nat, G u ->
          positive_nat_seq u /\
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
          (forall n : Nat, n < N -> u n = beta n)) /\
        (forall a : Nat -> Nat,
          positive_nat_seq a ->
          (forall n : Nat, beta n <= a n /\ a n <= gamma n) ->
          (forall n : Nat, n < N -> a n = beta n) ->
            exists u : Nat -> Nat,
              G u /\ (forall n : Nat, n < N + d -> u n = a n)) /\
        forall u : Nat -> Nat, G u ->
          forall v : Nat -> Nat, G v ->
            exists r : Nat,
              exists chain : Nat -> Nat -> Nat,
                chain 0 = u /\
                chain r = v /\
                (forall m : Nat, m <= r -> G (chain m)) /\
                forall m : Nat, m < r ->
                  exists k : Nat,
                    N <= k /\
                    k < N + d /\
                    ((chain m k + 1 = chain (m + 1) k) \/
                      (chain (m + 1) k + 1 = chain m k)) /\
                    forall n : Nat, n < N + d -> Not (n = k) ->
                      chain (m + 1) n = chain m n := by
  classical
  intro N
  let L : ℕ := N + d
  have hbeta_pos : ∀ n : ℕ, 0 < beta n := hadm.1
  have hbounds : ∀ n : ℕ, beta n ≤ gamma n := hadm.2.2.2.2
  let ambient : Set (ℕ → ℕ) :=
    Classical.choose (negative_admissible_prefix_grid_path
      (d := d) (beta := beta) (gamma := gamma) hadm N)
  let parentGrid : Prop := Set.Finite ambient
  have hparentGrid : parentGrid := by
    have hspec := Classical.choose_spec (negative_admissible_prefix_grid_path
      (d := d) (beta := beta) (gamma := gamma) hadm N)
    exact hspec.1
  let coordSet : Fin L → Finset ℕ := fun i =>
    if i.val < N then {beta i.val} else Finset.Icc (beta i.val) (gamma i.val)
  let prefixes : Finset (Fin L → ℕ) := Fintype.piFinset coordSet
  let extend : (Fin L → ℕ) → ℕ → ℕ := fun p n =>
    if h : n < L then p ⟨n, h⟩ else beta n
  let F : Finset (ℕ → ℕ) := prefixes.image extend
  let G : Set (ℕ → ℕ) := {u | u ∈ F ∧ parentGrid}
  have prefix_mem :
      ∀ {p : Fin L → ℕ}, p ∈ prefixes → ∀ i : Fin L, p i ∈ coordSet i := by
    intro p hp
    simpa [prefixes] using hp
  have prefix_bounds :
      ∀ {p : Fin L → ℕ}, p ∈ prefixes →
        ∀ i : Fin L, beta i.val ≤ p i ∧ p i ≤ gamma i.val := by
    intro p hp i
    have hmem := prefix_mem hp i
    by_cases hi : i.val < N
    · have hpi : p i = beta i.val := by
        simpa [coordSet, hi] using hmem
      exact ⟨by simpa [hpi], by simpa [hpi] using hbounds i.val⟩
    · exact Finset.mem_Icc.mp (by simpa [coordSet, hi] using hmem)
  have prefix_fixed :
      ∀ {p : Fin L → ℕ}, p ∈ prefixes →
        ∀ i : Fin L, i.val < N → p i = beta i.val := by
    intro p hp i hi
    have hmem := prefix_mem hp i
    simpa [coordSet, hi] using hmem
  let AdjPrefix (p q : Fin L → ℕ) : Prop :=
    ∃ k : Fin L,
      N ≤ k.val ∧
      ((p k + 1 = q k) ∨ (q k + 1 = p k)) ∧
      ∀ n : Fin L, n ≠ k → q n = p n
  let PrefixPath (p q : Fin L → ℕ) : Prop :=
    ∃ r : ℕ,
      ∃ chain : ℕ → Fin L → ℕ,
        chain 0 = p ∧
        chain r = q ∧
        (∀ m : ℕ, m ≤ r → chain m ∈ prefixes) ∧
        ∀ m : ℕ, m < r → AdjPrefix (chain m) (chain (m + 1))
  have prefix_path_refl : ∀ {p : Fin L → ℕ}, p ∈ prefixes → PrefixPath p p := by
    intro p hp
    refine ⟨0, fun _ => p, rfl, rfl, ?_, ?_⟩
    · intro m hm
      exact hp
    · intro m hm
      omega
  have prefix_path_cons :
      ∀ {p p' q : Fin L → ℕ},
        p ∈ prefixes → AdjPrefix p p' → PrefixPath p' q → PrefixPath p q := by
    intro p p' q hp hadj hpath
    rcases hpath with ⟨r, chain, h0, hr, hmem, hstep⟩
    refine ⟨r + 1, fun m => if m = 0 then p else chain (m - 1), ?_, ?_, ?_, ?_⟩
    · simp
    · have hne : r + 1 ≠ 0 := by omega
      have hsub : (r + 1) - 1 = r := by omega
      simpa [hne, hsub] using hr
    · intro m hm
      by_cases hm0 : m = 0
      · simpa [hm0] using hp
      · have hm' : m - 1 ≤ r := by omega
        simpa [hm0] using hmem (m - 1) hm'
    · intro m hm
      by_cases hm0 : m = 0
      · subst m
        simpa [h0] using hadj
      · have hlt : m - 1 < r := by omega
        have hsucc_ne : m + 1 ≠ 0 := by omega
        have hsub_succ : (m - 1) + 1 = m := by omega
        have hnext_sub : (m + 1) - 1 = m := by omega
        simpa [hm0, hsucc_ne, hsub_succ, hnext_sub] using hstep (m - 1) hlt
  let dist (p q : Fin L → ℕ) : ℕ := ∑ i : Fin L, Nat.dist (p i) (q i)
  have prefix_connected :
      ∀ p q : Fin L → ℕ, p ∈ prefixes → q ∈ prefixes → PrefixPath p q := by
    intro p q hp hq
    refine (Nat.strong_induction_on
      (p := fun M => ∀ p q : Fin L → ℕ,
        p ∈ prefixes → q ∈ prefixes → dist p q = M → PrefixPath p q)
      (dist p q) ?_) p q hp hq rfl
    intro M ih p q hp hq hdist
    by_cases hpq : p = q
    · subst q
      exact prefix_path_refl hp
    · have hk_exists : ∃ k : Fin L, p k ≠ q k := by
        by_contra h
        apply hpq
        funext i
        by_contra hi
        exact h ⟨i, hi⟩
      rcases hk_exists with ⟨k, hkneq⟩
      have hNk : N ≤ k.val := by
        by_contra hnot
        have hkltN : k.val < N := Nat.lt_of_not_ge hnot
        have hpfix := prefix_fixed hp k hkltN
        have hqfix := prefix_fixed hq k hkltN
        exact hkneq (hpfix.trans hqfix.symm)
      by_cases hlt : p k < q k
      · let p' : Fin L → ℕ := Function.update p k (p k + 1)
        have hp' : p' ∈ prefixes := by
          have hp_all : ∀ i : Fin L, p' i ∈ coordSet i := by
            intro i
            by_cases hik : i = k
            · subst i
              have hnot : ¬ k.val < N := not_lt_of_ge hNk
              have hp_bound := prefix_bounds hp k
              have hq_bound := prefix_bounds hq k
              have hmem : p k + 1 ∈ Finset.Icc (beta k.val) (gamma k.val) := by
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              simpa [coordSet, hnot, p', Function.update] using hmem
            · have hsame : p' i = p i := by
                simp [p', hik]
              have hmem : p i ∈ coordSet i := prefix_mem hp i
              simpa [hsame] using hmem
          simpa [prefixes] using hp_all
        have hadj : AdjPrefix p p' := by
          refine ⟨k, hNk, ?_, ?_⟩
          · left
            simp [p']
          · intro n hn
            simp [p', hn]
        have hdist_lt : dist p' q < M := by
          rw [← hdist]
          apply Finset.sum_lt_sum
          · intro i hi
            by_cases hik : i = k
            · subst i
              have hle_old : p k ≤ q k := Nat.le_of_lt hlt
              have hle_new : p k + 1 ≤ q k := by omega
              have hdist_new : Nat.dist (p k + 1) (q k) = q k - (p k + 1) :=
                Nat.dist_eq_sub_of_le hle_new
              have hdist_old : Nat.dist (p k) (q k) = q k - p k :=
                Nat.dist_eq_sub_of_le hle_old
              simp [p', hdist_new, hdist_old]
              omega
            · have hsame : p' i = p i := by
                simp [p', hik]
              simp [hsame]
          · refine ⟨k, Finset.mem_univ k, ?_⟩
            have hle_old : p k ≤ q k := Nat.le_of_lt hlt
            have hle_new : p k + 1 ≤ q k := by omega
            have hdist_new : Nat.dist (p k + 1) (q k) = q k - (p k + 1) :=
              Nat.dist_eq_sub_of_le hle_new
            have hdist_old : Nat.dist (p k) (q k) = q k - p k :=
              Nat.dist_eq_sub_of_le hle_old
            simp [p', hdist_new, hdist_old]
            omega
        exact prefix_path_cons hp hadj (ih (dist p' q) hdist_lt p' q hp' hq rfl)
      · have hq_lt : q k < p k := by
          have hle : q k ≤ p k := Nat.le_of_not_gt hlt
          exact lt_of_le_of_ne hle (fun h => hkneq h.symm)
        let p' : Fin L → ℕ := Function.update p k (p k - 1)
        have hp' : p' ∈ prefixes := by
          have hp_all : ∀ i : Fin L, p' i ∈ coordSet i := by
            intro i
            by_cases hik : i = k
            · subst i
              have hnot : ¬ k.val < N := not_lt_of_ge hNk
              have hp_bound := prefix_bounds hp k
              have hq_bound := prefix_bounds hq k
              have hmem : p k - 1 ∈ Finset.Icc (beta k.val) (gamma k.val) := by
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              simpa [coordSet, hnot, p', Function.update] using hmem
            · have hsame : p' i = p i := by
                simp [p', hik]
              have hmem : p i ∈ coordSet i := prefix_mem hp i
              simpa [hsame] using hmem
          simpa [prefixes] using hp_all
        have hadj : AdjPrefix p p' := by
          refine ⟨k, hNk, ?_, ?_⟩
          · right
            have hpos : 0 < p k := by omega
            simp [p']
            omega
          · intro n hn
            simp [p', hn]
        have hdist_lt : dist p' q < M := by
          rw [← hdist]
          apply Finset.sum_lt_sum
          · intro i hi
            by_cases hik : i = k
            · subst i
              have hle_old : q k ≤ p k := le_of_lt hq_lt
              have hle_new : q k ≤ p k - 1 := by omega
              have hdist_new : Nat.dist (p k - 1) (q k) = (p k - 1) - q k := by
                rw [Nat.dist_comm]
                exact Nat.dist_eq_sub_of_le hle_new
              have hdist_old : Nat.dist (p k) (q k) = p k - q k := by
                rw [Nat.dist_comm]
                exact Nat.dist_eq_sub_of_le hle_old
              simp [p', hdist_new, hdist_old]
              omega
            · have hsame : p' i = p i := by
                simp [p', hik]
              simp [hsame]
          · refine ⟨k, Finset.mem_univ k, ?_⟩
            have hle_old : q k ≤ p k := le_of_lt hq_lt
            have hle_new : q k ≤ p k - 1 := by omega
            have hdist_new : Nat.dist (p k - 1) (q k) = (p k - 1) - q k := by
              rw [Nat.dist_comm]
              exact Nat.dist_eq_sub_of_le hle_new
            have hdist_old : Nat.dist (p k) (q k) = p k - q k := by
              rw [Nat.dist_comm]
              exact Nat.dist_eq_sub_of_le hle_old
            simp [p', hdist_new, hdist_old]
            omega
        exact prefix_path_cons hp hadj (ih (dist p' q) hdist_lt p' q hp' hq rfl)
  have hF_adm :
      ∀ u : ℕ → ℕ, G u →
        positive_nat_seq u ∧
        (∀ n : ℕ, beta n ≤ u n ∧ u n ≤ gamma n) ∧
        (∀ n : ℕ, n < N → u n = beta n) := by
    intro u hu
    have huF : u ∈ F := hu.1
    rcases Finset.mem_image.mp huF with ⟨p, hp, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro n
      by_cases hn : n < L
      · have hp_bounds := prefix_bounds hp ⟨n, hn⟩
        have hpos : 0 < p ⟨n, hn⟩ := lt_of_lt_of_le (hbeta_pos n) hp_bounds.1
        simpa [extend, hn] using hpos
      · simpa [extend, hn] using hbeta_pos n
    · intro n
      by_cases hn : n < L
      · have hp_bounds := prefix_bounds hp ⟨n, hn⟩
        simpa [extend, hn] using hp_bounds
      · have hb : beta n ≤ beta n ∧ beta n ≤ gamma n := ⟨le_rfl, hbounds n⟩
        simpa [extend, hn] using hb
    · intro n hn
      have hnL : n < L := by omega
      have hfixed := prefix_fixed hp ⟨n, hnL⟩ hn
      simpa [extend, hnL] using hfixed
  have hrep :
      ∀ a : ℕ → ℕ,
        positive_nat_seq a →
        (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) →
        (∀ n : ℕ, n < N → a n = beta n) →
          ∃ u : ℕ → ℕ,
            G u ∧ (∀ n : ℕ, n < N + d → u n = a n) := by
    intro a ha_pos ha_bounds ha_fixed
    let p : Fin L → ℕ := fun i => a i.val
    have hp : p ∈ prefixes := by
      have hp' : ∀ i : Fin L, p i ∈ coordSet i := by
        intro i
        by_cases hi : i.val < N
        · have hfix := ha_fixed i.val hi
          simpa [coordSet, hi, p, hfix]
        · have hmem : p i ∈ Finset.Icc (beta i.val) (gamma i.val) := by
            exact Finset.mem_Icc.mpr (ha_bounds i.val)
          simpa [coordSet, hi] using hmem
      simpa [prefixes] using hp'
    refine ⟨extend p, ?_, ?_⟩
    · have hmem : extend p ∈ F := Finset.mem_image.mpr ⟨p, hp, rfl⟩
      exact ⟨hmem, hparentGrid⟩
    · intro n hn
      have hnL : n < L := by simpa [L] using hn
      simp [extend, hnL, p]
  have hpath :
      ∀ u : ℕ → ℕ, G u →
        ∀ v : ℕ → ℕ, G v →
          ∃ r : ℕ,
            ∃ chain : ℕ → ℕ → ℕ,
              chain 0 = u ∧
              chain r = v ∧
              (∀ m : ℕ, m ≤ r → G (chain m)) ∧
              ∀ m : ℕ, m < r →
                ∃ k : ℕ,
                  N ≤ k ∧
                  k < N + d ∧
                  ((chain m k + 1 = chain (m + 1) k) ∨
                    (chain (m + 1) k + 1 = chain m k)) ∧
                  ∀ n : ℕ, n < N + d → Not (n = k) →
                    chain (m + 1) n = chain m n := by
    intro u hu v hv
    have huF : u ∈ F := hu.1
    have hvF : v ∈ F := hv.1
    rcases Finset.mem_image.mp huF with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hvF with ⟨q, hq, rfl⟩
    rcases prefix_connected p q hp hq with ⟨r, chain, h0, hr, hmem, hstep⟩
    refine ⟨r, fun m => extend (chain m), ?_, ?_, ?_, ?_⟩
    · simpa [h0]
    · simpa [hr]
    · intro m hm
      have hmemF : extend (chain m) ∈ F := Finset.mem_image.mpr ⟨chain m, hmem m hm, rfl⟩
      exact ⟨hmemF, hparentGrid⟩
    · intro m hm
      rcases hstep m hm with ⟨k, hNk, hkstep, hksame⟩
      refine ⟨k.val, ?_, ?_, ?_, ?_⟩
      · exact hNk
      · simpa [L] using k.isLt
      · simpa [extend, k.isLt] using hkstep
      · intro n hn hnk
        have hnL : n < L := by simpa [L] using hn
        have hfin_ne : (⟨n, hnL⟩ : Fin L) ≠ k := by
          intro h
          apply hnk
          exact Fin.ext_iff.mp h
        have hsame := hksame ⟨n, hnL⟩ hfin_ne
        simpa [extend, hnL] using hsame
  refine ⟨G, ?_, hF_adm, hrep, hpath⟩
  have hfiniteF : Set.Finite ({u : ℕ → ℕ | u ∈ F}) := by
    simpa using (Finset.finite_toSet F)
  exact hfiniteF.subset (by
    intro u hu
    exact hu.1)

@[blueprint "lem:negative-terminal-completion-band-path"
  (statement := /-- Let $d>0$ and let $\beta_n\le\gamma_n$ be admissible integer
    intervals. For every $N\in\mathbb N$ there is a finite terminal completion band
    $G_N$ consisting of positive sequences bounded between $\beta$ and $\gamma$, equal
    to $\beta$ at every coordinate except possibly $N+d-1$. The band contains the two
    terminal endpoints with values $\beta_{N+d-1}$ and $\gamma_{N+d-1}$ at that
    coordinate. Moreover, any two members of $G_N$ are joined inside $G_N$ by a finite
    chain in which each step changes exactly the terminal coordinate $k$ satisfying
    $k+1=N+d$ by one unit and leaves all coordinates below $N+d$ other than $k$ fixed. -/)
  (proof := /-- Fix $N$ and put $k=N+d-1$, which is the terminal coordinate because
    $d>0$. By \cref{def:interval-admissible}, the integer interval
    $[\beta_k,\gamma_k]$ is finite and nonempty, and both endpoint sequences obtained by
    changing only the $k$th coordinate of $\beta$ remain positive and bounded between
    $\beta$ and $\gamma$. Let $G_N$ be precisely the finite family of such one-coordinate
    modifications. The lower endpoint and upper endpoint belong to $G_N$ by construction.
    If two elements of $G_N$ have terminal values $p$ and $q$, order the integers between
    $p$ and $q$ and change the terminal value by one at a time. Every intermediate value
    remains in $[\beta_k,\gamma_k]$, all nonterminal coordinates stay equal to $\beta$,
    and each consecutive pair therefore satisfies the displayed terminal-adjacency
    condition. This gives the asserted finite chain. -/)
  (title := /-- Terminal completion-band connectivity -/)
  (latexEnv := "lemma")]
lemma negative_terminal_completion_band_path
    {d : Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hadm : interval_admissible beta gamma) :
    forall N : Nat,
      exists G : Set (Nat -> Nat),
        Set.Finite G /\
        (forall u : Nat -> Nat, G u ->
          positive_nat_seq u /\
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
          (forall n : Nat, n < N + d - 1 -> u n = beta n) /\
          (forall n : Nat, N + d <= n -> u n = beta n)) /\
        (exists u_low u_high : Nat -> Nat,
          G u_low /\ G u_high /\
          u_low (N + d - 1) = beta (N + d - 1) /\
          u_high (N + d - 1) = gamma (N + d - 1) /\
          (forall n : Nat, Not (n = N + d - 1) ->
            u_low n = beta n /\ u_high n = beta n)) /\
        forall u : Nat -> Nat, G u ->
          forall v : Nat -> Nat, G v ->
            exists r : Nat,
              exists chain : Nat -> Nat -> Nat,
                chain 0 = u /\
                chain r = v /\
                (forall m : Nat, m <= r -> G (chain m)) /\
                forall m : Nat, m < r ->
                  exists k : Nat,
                    N <= k /\
                    k + 1 = N + d /\
                    ((chain m k + 1 = chain (m + 1) k) \/
                      (chain (m + 1) k + 1 = chain m k)) /\
                    forall n : Nat, n < N + d -> Not (n = k) ->
                      chain (m + 1) n = chain m n := by
  classical
  intro N
  let K : Nat := N + d - 1
  let setVal : Nat -> Nat -> Nat := fun t n => if n = K then t else beta n
  let F : Finset (Nat -> Nat) := (Finset.Icc (beta K) (gamma K)).image setVal
  let G : Set (Nat -> Nat) := {u | u ∈ F}
  have hbeta_pos : positive_nat_seq beta := hadm.1
  have hle : forall n : Nat, beta n <= gamma n := hadm.2.2.2.2
  have hK_ge : N <= K := by
    dsimp [K]
    omega
  have hK_succ : K + 1 = N + d := by
    dsimp [K]
    omega
  have hmem_of_bounds : forall t : Nat, beta K <= t -> t <= gamma K -> G (setVal t) := by
    intro t hlow hhigh
    change setVal t ∈ F
    exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨hlow, hhigh⟩, rfl⟩
  have hmem_cases : forall {u : Nat -> Nat}, G u ->
      exists t : Nat, beta K <= t ∧ t <= gamma K ∧ u = setVal t := by
    intro u hu
    change u ∈ F at hu
    rcases Finset.mem_image.mp hu with ⟨t, ht, htu⟩
    exact ⟨t, (Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2, htu.symm⟩
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · have hfiniteF : Set.Finite ({u : Nat -> Nat | u ∈ F}) := by
      simpa using (Finset.finite_toSet F)
    simpa [G] using hfiniteF
  · intro u hu
    rcases hmem_cases hu with ⟨t, hlow, hhigh, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n
      by_cases hn : n = K
      · have htpos : 0 < t := Nat.lt_of_lt_of_le (hbeta_pos K) hlow
        simpa [setVal, hn] using htpos
      · simpa [setVal, hn] using hbeta_pos n
    · intro n
      by_cases hn : n = K
      · constructor
        · simpa [setVal, hn] using hlow
        · simpa [setVal, hn] using hhigh
      · constructor
        · simp [setVal, hn]
        · simpa [setVal, hn] using hle n
    · intro n hn
      have hne : n ≠ K := by
        dsimp [K]
        omega
      simpa [setVal, hne]
    · intro n hn
      have hne : n ≠ K := by
        dsimp [K]
        omega
      simpa [setVal, hne]
  · refine ⟨setVal (beta K), setVal (gamma K), ?_, ?_, ?_, ?_, ?_⟩
    · exact hmem_of_bounds (beta K) le_rfl (hle K)
    · exact hmem_of_bounds (gamma K) (hle K) le_rfl
    · change setVal (beta K) K = beta K
      simp [setVal]
    · change setVal (gamma K) K = gamma K
      simp [setVal]
    · intro n hn
      have hne : n ≠ K := by
        intro h
        apply hn
        simpa [K] using h
      constructor <;> simp [setVal, hne]
  · intro u hu v hv
    rcases hmem_cases hu with ⟨p, hp_low, hp_high, rfl⟩
    rcases hmem_cases hv with ⟨q, hq_low, hq_high, rfl⟩
    by_cases hpq : p <= q
    · let chain : Nat -> Nat -> Nat := fun m => setVal (p + m)
      refine ⟨q - p, chain, ?_, ?_, ?_, ?_⟩
      · simpa [chain]
      · have hfinal : p + (q - p) = q := Nat.add_sub_of_le hpq
        simpa [chain, hfinal]
      · intro m hm
        have hmq : p + m <= q := by
          omega
        exact hmem_of_bounds (p + m) (by omega) (by omega)
      · intro m hm
        refine ⟨K, hK_ge, hK_succ, ?_, ?_⟩
        · left
          have hstep : p + m + 1 = p + (m + 1) := by
            omega
          simpa [chain, setVal] using hstep
        · intro n hn hnk
          simpa [chain, setVal, hnk]
    · have hqp : q <= p := Nat.le_of_lt (Nat.lt_of_not_ge hpq)
      let chain : Nat -> Nat -> Nat := fun m => setVal (p - m)
      refine ⟨p - q, chain, ?_, ?_, ?_, ?_⟩
      · simpa [chain]
      · have hfinal : p - (p - q) = q := by
          omega
        simpa [chain, hfinal]
      · intro m hm
        have hq_le : q <= p - m := by
          omega
        exact hmem_of_bounds (p - m) (by omega) (by omega)
      · intro m hm
        refine ⟨K, hK_ge, hK_succ, ?_, ?_⟩
        · right
          have hstep : p - (m + 1) + 1 = p - m := by
            omega
          simpa [chain, setVal] using hstep
        · intro n hn hnk
          simpa [chain, setVal, hnk]

@[blueprint "lem:negative-icc-overlap-of-abs-sub-le"
  (statement := /-- Let $L_1,L_2,T\in\mathbb R$ with $T\ge0$. If
    $|L_1-L_2|\le T$, then the closed intervals $[L_1,L_1+T]$ and
    $[L_2,L_2+T]$ have a common point. -/)
  (proof := /-- Take $t=\max\{L_1,L_2\}$. The lower bounds are immediate. The inequality
    $L_2\le L_1+T$ follows from $L_2-L_1\le |L_1-L_2|\le T$, and the inequality
    $L_1\le L_2+T$ follows symmetrically. Hence $t$ lies in both closed intervals. -/)
  (title := /-- Overlap criterion for equal-length closed intervals -/)
  (latexEnv := "lemma")]
lemma negative_icc_overlap_of_abs_sub_le
    {L1 L2 T : ℝ}
    (hT : 0 ≤ T)
    (hgap : |L1 - L2| ≤ T) :
    ∃ t : ℝ, Set.Icc L1 (L1 + T) t ∧ Set.Icc L2 (L2 + T) t := by
  refine ⟨max L1 L2, ?_, ?_⟩
  · refine ⟨le_max_left L1 L2, ?_⟩
    refine max_le ?_ ?_
    · linarith
    · have h : -(L1 - L2) ≤ T := by
        exact (neg_le_abs (L1 - L2)).trans hgap
      linarith
  · refine ⟨le_max_right L1 L2, ?_⟩
    refine max_le ?_ ?_
    · have h : L1 - L2 ≤ T := by
        exact (le_abs_self (L1 - L2)).trans hgap
      linarith
    · linarith

@[blueprint "lem:negative-lower-tail-first-term-le"
  (statement := /-- Let $\beta$ be a positive integer sequence whose reciprocal weighted
    windows are summable. For every level $N$, the first shifted lower-window term is at
    most the all-ones lower weighted tail after $N$. -/)
  (proof := /-- By positivity of $\beta$ and \cref{def:weighted-window}, every shifted
    lower-window reciprocal is non-negative. The summability hypothesis gives summability
    of the shifted reciprocal sequence. Applying the finite-sum comparison to the
    singleton initial segment of this shifted sequence and then unfolding
    \cref{def:weighted-tail} gives the desired lower bound for the tail. -/)
  (title := /-- The lower tail dominates its first term -/)
  (latexEnv := "lemma")]
lemma negative_lower_tail_first_term_le
    {d : ℕ} {w : Fin d → ℕ} {beta : ℕ → ℕ}
    (hbeta_pos : positive_nat_seq beta)
    (hsum : Summable (fun n : ℕ => (weighted_window d w beta n)⁻¹)) :
    ∀ N : ℕ,
      (1 : ℝ) / weighted_window d w beta (N + 1) ≤
        weighted_tail d w beta (fun _ : ℕ => 1) N := by
  intro N
  have hwin_beta_pos : ∀ n : ℕ, 0 < weighted_window d w beta n := by
    intro n
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    have hpos : 0 < (beta (n + j.val) : ℝ) := by
      exact_mod_cast hbeta_pos (n + j.val)
    exact pow_pos hpos (w j)
  have hterm_nonneg :
      ∀ m : ℕ, 0 ≤ (1 : ℝ) / weighted_window d w beta (N + 1 + m) := by
    intro m
    exact div_nonneg zero_le_one (le_of_lt (hwin_beta_pos (N + 1 + m)))
  have hsum_beta_tail :
      Summable (fun m : ℕ => (1 : ℝ) / weighted_window d w beta (N + 1 + m)) := by
    have hinj : Function.Injective (fun m : ℕ => N + 1 + m) := by
      intro x y hxy
      exact Nat.add_left_cancel hxy
    have hsum_one : Summable (fun n : ℕ => (1 : ℝ) / weighted_window d w beta n) := by
      simpa [one_div] using hsum
    simpa [Function.comp_def] using hsum_one.comp_injective hinj
  have hsingle_le :
      (∑ m ∈ Finset.range 1, (1 : ℝ) / weighted_window d w beta (N + 1 + m)) ≤
        ∑' m : ℕ, (1 : ℝ) / weighted_window d w beta (N + 1 + m) := by
    exact hsum_beta_tail.sum_le_tsum (Finset.range 1) (fun m hm => hterm_nonneg m)
  rw [weighted_tail]
  simpa using hsingle_le

@[blueprint "lem:negative-add-one-pow-sub-pow-le"
  (statement := /-- If $x\ge0$, then for every $r\in\mathbb N$,
    $(x+1)^r-x^r\le r(x+1)^{r-1}$. -/)
  (proof := /-- Induct on $r$. The case $r=0$ is immediate. For the successor step, use
    $(x+1)^{r+1}-x^{r+1}=((x+1)^r-x^r)(x+1)+x^r$, apply the induction hypothesis to the
    first factor, and use $x^r\le(x+1)^r$ because $0\le x\le x+1$. -/)
  (title := /-- One-step power difference bound -/)
  (latexEnv := "lemma")]
lemma negative_add_one_pow_sub_pow_le
    {x : ℝ}
    (hx : 0 ≤ x) :
    ∀ r : ℕ, (x + 1) ^ r - x ^ r ≤ (r : ℝ) * (x + 1) ^ (r - 1) := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
      have hx1_nonneg : 0 ≤ x + 1 := by linarith
      have hx_le_x1 : x ≤ x + 1 := by linarith
      have hxpow_le : x ^ r ≤ (x + 1) ^ r := pow_le_pow_left₀ hx hx_le_x1 r
      have hdecomp :
          (x + 1) ^ (r + 1) - x ^ (r + 1) =
            ((x + 1) ^ r - x ^ r) * (x + 1) + x ^ r := by
        rw [pow_succ, pow_succ]
        ring
      calc
        (x + 1) ^ (r + 1) - x ^ (r + 1)
            = ((x + 1) ^ r - x ^ r) * (x + 1) + x ^ r := hdecomp
        _ ≤ ((r : ℝ) * (x + 1) ^ (r - 1)) * (x + 1) + (x + 1) ^ r := by
          gcongr
        _ ≤ (r : ℝ) * (x + 1) ^ r + (x + 1) ^ r := by
          by_cases hr : r = 0
          · subst r
            simp
          · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
            have hpow : (x + 1) ^ (r - 1) * (x + 1) = (x + 1) ^ r := by
              rw [← pow_succ]
              congr
              omega
            rw [mul_assoc, hpow]
        _ = ((r + 1 : ℕ) : ℝ) * (x + 1) ^ ((r + 1) - 1) := by
          simp
          ring

@[blueprint "lem:negative-inv-pow-succ-gap-le"
  (statement := /-- For $a>0$ and $r\in\mathbb N$, the reciprocal powers at adjacent
    positive integers satisfy
    $\left|a^{-r}-(a+1)^{-r}\right|\le r a^{-(r+1)}$. -/)
  (proof := /-- Put $x=a$. Since $x>0$, the reciprocal at $x$ is at least the reciprocal
    at $x+1$, so the absolute value can be removed. Express the difference over the
    common denominator $x^r(x+1)^r$, apply
    \cref{lem:negative-add-one-pow-sub-pow-le} to the numerator, and then enlarge the
    denominator by replacing $x+1$ with $x$. -/)
  (title := /-- Adjacent reciprocal-power gap bound -/)
  (latexEnv := "lemma")]
lemma negative_inv_pow_succ_gap_le
    {a r : ℕ}
    (ha : 0 < a) :
    |(1 : ℝ) / (a : ℝ) ^ r - (1 : ℝ) / ((a + 1 : ℕ) : ℝ) ^ r| ≤
      (r : ℝ) / (a : ℝ) ^ (r + 1) := by
  have ha_pos : 0 < (a : ℝ) := by exact_mod_cast ha
  have ha_nonneg : 0 ≤ (a : ℝ) := le_of_lt ha_pos
  have ha1_pos : 0 < ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos a
  have ha_le_ha1 : (a : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ a
  have hpow_pos : 0 < (a : ℝ) ^ r := pow_pos ha_pos r
  have hpow1_pos : 0 < ((a + 1 : ℕ) : ℝ) ^ r := pow_pos ha1_pos r
  have hpow_le : (a : ℝ) ^ r ≤ ((a + 1 : ℕ) : ℝ) ^ r :=
    pow_le_pow_left₀ ha_nonneg ha_le_ha1 r
  have hdiff_nonneg :
      0 ≤ (1 : ℝ) / (a : ℝ) ^ r - (1 : ℝ) / ((a + 1 : ℕ) : ℝ) ^ r := by
    rw [one_div, one_div]
    exact sub_nonneg.mpr ((inv_le_inv₀ hpow1_pos hpow_pos).2 hpow_le)
  rw [abs_of_nonneg hdiff_nonneg]
  have hnum_le :
      ((a + 1 : ℕ) : ℝ) ^ r - (a : ℝ) ^ r ≤
        (r : ℝ) * ((a + 1 : ℕ) : ℝ) ^ (r - 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      negative_add_one_pow_sub_pow_le (x := (a : ℝ)) ha_nonneg r
  have hden_pos : 0 < (a : ℝ) ^ r * ((a + 1 : ℕ) : ℝ) ^ r :=
    mul_pos hpow_pos hpow1_pos
  have hdiff_eq :
      (1 : ℝ) / (a : ℝ) ^ r - (1 : ℝ) / ((a + 1 : ℕ) : ℝ) ^ r =
        (((a + 1 : ℕ) : ℝ) ^ r - (a : ℝ) ^ r) /
          ((a : ℝ) ^ r * ((a + 1 : ℕ) : ℝ) ^ r) := by
    field_simp [hpow_pos.ne', hpow1_pos.ne']
  calc
    (1 : ℝ) / (a : ℝ) ^ r - (1 : ℝ) / ((a + 1 : ℕ) : ℝ) ^ r
        = (((a + 1 : ℕ) : ℝ) ^ r - (a : ℝ) ^ r) /
            ((a : ℝ) ^ r * ((a + 1 : ℕ) : ℝ) ^ r) := hdiff_eq
    _ ≤ ((r : ℝ) * ((a + 1 : ℕ) : ℝ) ^ (r - 1)) /
          ((a : ℝ) ^ r * ((a + 1 : ℕ) : ℝ) ^ r) := by
      exact div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
    _ = (r : ℝ) /
          ((a : ℝ) ^ r * ((a + 1 : ℕ) : ℝ)) := by
      by_cases hr : r = 0
      · subst r
        simp
      · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
        have hpow_split :
            ((a + 1 : ℕ) : ℝ) ^ r =
              ((a + 1 : ℕ) : ℝ) ^ (r - 1) * ((a + 1 : ℕ) : ℝ) := by
          rw [← pow_succ]
          congr
          omega
        rw [hpow_split]
        field_simp [hpow_pos.ne', ha1_pos.ne', pow_ne_zero (r - 1) ha1_pos.ne']
    _ ≤ (r : ℝ) / ((a : ℝ) ^ r * (a : ℝ)) := by
      have hden_le : (a : ℝ) ^ r * (a : ℝ) ≤ (a : ℝ) ^ r * ((a + 1 : ℕ) : ℝ) := by
        exact mul_le_mul_of_nonneg_left ha_le_ha1 (le_of_lt hpow_pos)
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hpow_pos ha_pos) hden_le
    _ = (r : ℝ) / (a : ℝ) ^ (r + 1) := by
      rw [pow_succ]

@[blueprint "lem:negative-condition-term-le-terminal-ratio"
  (statement := /-- Let $d>0$ and let $j_*$ be the last index of $\operatorname{Fin}(d)$.
    For admissible interval data $\beta\le\gamma$, the negative condition term at level
    $N$ is bounded above by the ratio between the lower terminal product
    $\prod_{j<d-1}\beta_{N+j}^{w_j}\beta_{N+d-1}^{w_{d-1}+1}$ and the next lower window
    $\operatorname{weighted\_window}(d,w,\beta,N+1)$. -/)
  (proof := /-- Replace each denominator $\gamma_{N+j+1}$ in
    \cref{def:negative-condition-term} by the smaller denominator $\beta_{N+j+1}$,
    using \cref{def:interval-admissible}. The product of the resulting beta-ratios is
    rewritten as a quotient of products; separating the last index in the numerator gives
    the displayed terminal product, while the denominator is exactly
    \cref{def:weighted-window} at level $N+1$. -/)
  (title := /-- The negative condition term is below the terminal ratio -/)
  (latexEnv := "lemma")]
lemma negative_condition_term_le_terminal_ratio
    {d : ℕ} {w : Fin d → ℕ} {beta gamma : ℕ → ℕ} {jlast : Fin d}
    (hjlast : jlast.val + 1 = d)
    (hadm : interval_admissible beta gamma) :
    ∀ N : ℕ,
      negative_condition_term d w beta gamma N ≤
        ((∏ j ∈ (Finset.univ.erase jlast),
            (beta (N + j.val) : ℝ) ^ (w j)) *
          (beta (N + jlast.val) : ℝ) ^ (w jlast + 1)) /
          weighted_window d w beta (N + 1) := by
  intro N
  let actualRatio : Fin d → ℝ := fun j =>
    if j.val + 1 = d then
      (beta (N + j.val) : ℝ) / (beta (N + j.val + 1) : ℝ)
    else
      (beta (N + j.val) : ℝ) / (gamma (N + j.val + 1) : ℝ)
  let betaRatio : Fin d → ℝ := fun j =>
    (beta (N + j.val) : ℝ) / (beta (N + j.val + 1) : ℝ)
  have hbeta_pos : positive_nat_seq beta := hadm.1
  have hgamma_pos : positive_nat_seq gamma := hadm.2.1
  have hbeta_le_gamma : ∀ n : ℕ, beta n ≤ gamma n := hadm.2.2.2.2
  have hactual_nonneg : ∀ j : Fin d, 0 ≤ actualRatio j := by
    intro j
    dsimp [actualRatio]
    split_ifs
    · exact div_nonneg (by positivity) (by positivity)
    · exact div_nonneg (by positivity) (by positivity)
  have hratio_le : ∀ j : Fin d, actualRatio j ≤ betaRatio j := by
    intro j
    dsimp [actualRatio, betaRatio]
    by_cases hj : j.val + 1 = d
    · simp [hj]
    · have hnum_nonneg : 0 ≤ (beta (N + j.val) : ℝ) := by positivity
      have hden_pos : 0 < (beta (N + j.val + 1) : ℝ) := by
        exact_mod_cast hbeta_pos (N + j.val + 1)
      have hden_le : (beta (N + j.val + 1) : ℝ) ≤ (gamma (N + j.val + 1) : ℝ) := by
        exact_mod_cast hbeta_le_gamma (N + j.val + 1)
      simpa [hj] using div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
  have hprod_le :
      (∏ j : Fin d, (actualRatio j) ^ (w j)) ≤
        ∏ j : Fin d, (betaRatio j) ^ (w j) := by
    refine Finset.prod_le_prod ?_ ?_
    · intro j hj
      exact pow_nonneg (hactual_nonneg j) (w j)
    · intro j hj
      exact pow_le_pow_left₀ (hactual_nonneg j) (hratio_le j) (w j)
  have hterm_nonneg : 0 ≤ (beta (N + d - 1) : ℝ) := by positivity
  have hcondition_le :
      negative_condition_term d w beta gamma N ≤
        (∏ j : Fin d, (betaRatio j) ^ (w j)) * (beta (N + d - 1) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hprod_le hterm_nonneg
    simpa [negative_condition_term, actualRatio] using hmul
  have hjlast_index : N + jlast.val = N + d - 1 := by omega
  have hnum_factor :
      (∏ j : Fin d, (beta (N + j.val) : ℝ) ^ (w j)) =
        (∏ j ∈ (Finset.univ.erase jlast), (beta (N + j.val) : ℝ) ^ (w j)) *
          (beta (N + jlast.val) : ℝ) ^ (w jlast) := by
    simpa using
      (Finset.prod_erase_mul (s := (Finset.univ : Finset (Fin d)))
        (f := fun j : Fin d => (beta (N + j.val) : ℝ) ^ (w j))
        (a := jlast) (Finset.mem_univ jlast)).symm
  have hden_eq :
      (∏ j : Fin d, (beta (N + j.val + 1) : ℝ) ^ (w j)) =
        weighted_window d w beta (N + 1) := by
    unfold weighted_window
    apply Finset.prod_congr rfl
    intro j hj
    have hidx : N + j.val + 1 = N + 1 + j.val := by omega
    rw [hidx]
  have hbeta_ratio_eq :
      (∏ j : Fin d, (betaRatio j) ^ (w j)) * (beta (N + d - 1) : ℝ) =
        ((∏ j ∈ (Finset.univ.erase jlast),
            (beta (N + j.val) : ℝ) ^ (w j)) *
          (beta (N + jlast.val) : ℝ) ^ (w jlast + 1)) /
          weighted_window d w beta (N + 1) := by
    have hden_pos : 0 < weighted_window d w beta (N + 1) := by
      unfold weighted_window
      refine Finset.prod_pos ?_
      intro j hj
      exact pow_pos (by exact_mod_cast hbeta_pos (N + 1 + j.val)) (w j)
    dsimp [betaRatio]
    simp_rw [div_pow]
    rw [Finset.prod_div_distrib]
    rw [hden_eq]
    rw [hnum_factor]
    rw [hjlast_index]
    field_simp [hden_pos.ne']
    rw [pow_succ]
    ring
  exact hcondition_le.trans_eq hbeta_ratio_eq

@[blueprint "lem:negative-terminal-partial-sum-gap-le-first-tail"
  (statement := /-- Fix the last index $j_*$ of $\operatorname{Fin}(d)$. If the negative
    condition term at level $N$ is at least $w_{j_*}$, then any two admissible positive
    sequences which differ by one only at the terminal coordinate $N+d-1$ have finite
    weighted partial sums through $N$ whose absolute difference is at most the first term
    of the lower tail, namely
    $\operatorname{weighted\_window}(d,w,\beta,N+1)^{-1}$. -/)
  (proof := /-- The two sequences agree below the terminal coordinate, so
    \cref{lem:negative-window-eq-of-agree-below} identifies every weighted window in the
    partial sums except the window beginning at $N$. Splitting the finite sums leaves only
    the terminal window. Factoring \cref{def:weighted-window} at the last index writes
    the two remaining terms as reciprocal powers at adjacent integers with a common
    positive factor. The estimate \cref{lem:negative-inv-pow-succ-gap-le} bounds this
    gap by $w_{j_*}$ divided by the common lower terminal product. Finally
    \cref{lem:negative-condition-term-le-terminal-ratio} and the large-condition
    hypothesis compare this quantity with the reciprocal lower window at $N+1$. -/)
  (title := /-- Terminal adjacent partial-sum gap is below the first lower tail -/)
  (latexEnv := "lemma")]
lemma negative_terminal_partial_sum_gap_le_first_tail
    {d : ℕ} {w : Fin d → ℕ} {beta gamma u v : ℕ → ℕ} {N : ℕ} {jlast : Fin d}
    (hjlast : jlast.val + 1 = d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hlarge : (w jlast : ℝ) ≤ negative_condition_term d w beta gamma N)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : ∀ n : ℕ, beta n ≤ u n ∧ u n ≤ gamma n)
    (hv_bounds : ∀ n : ℕ, beta n ≤ v n ∧ v n ≤ gamma n)
    (hadj : ∃ k : ℕ,
      N ≤ k ∧
      k + 1 = N + d ∧
      ((u k + 1 = v k) ∨ (v k + 1 = u k)) ∧
      (∀ n : ℕ, n < N + d → ¬ n = k → u n = v n)) :
    |(∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w u n) -
        (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w v n)| ≤
      (1 : ℝ) / weighted_window d w beta (N + 1) := by
  classical
  rcases hadj with ⟨k, hNk, hkterm, hadj_step, hsame⟩
  let r : ℕ := w jlast
  let C : ℝ := ∏ j ∈ (Finset.univ.erase jlast), (u (N + j.val) : ℝ) ^ (w j)
  let B : ℝ := ∏ j ∈ (Finset.univ.erase jlast), (beta (N + j.val) : ℝ) ^ (w j)
  have hbeta_pos : positive_nat_seq beta := hadm.1
  have hjlast_index : N + jlast.val = k := by omega
  have hk_index : k = N + jlast.val := hjlast_index.symm
  have hwin_beta_next_pos : 0 < weighted_window d w beta (N + 1) := by
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    exact pow_pos (by exact_mod_cast hbeta_pos (N + 1 + j.val)) (w j)
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    refine Finset.prod_nonneg ?_
    intro j hj
    exact pow_nonneg (by positivity) (w j)
  have hB_pos : 0 < B := by
    dsimp [B]
    refine Finset.prod_pos ?_
    intro j hj
    exact pow_pos (by exact_mod_cast hbeta_pos (N + j.val)) (w j)
  have hC_pos : 0 < C := by
    dsimp [C]
    refine Finset.prod_pos ?_
    intro j hj
    exact pow_pos (by exact_mod_cast hu_pos (N + j.val)) (w j)
  have hB_le_C : B ≤ C := by
    dsimp [B, C]
    refine Finset.prod_le_prod ?_ ?_
    · intro j hj
      exact pow_nonneg (by positivity) (w j)
    · intro j hj
      have hle : (beta (N + j.val) : ℝ) ≤ (u (N + j.val) : ℝ) := by
        exact_mod_cast (hu_bounds (N + j.val)).1
      exact pow_le_pow_left₀ (by positivity) hle (w j)
  have hagree_below_k : ∀ n : ℕ, n < k → u n = v n := by
    intro n hn
    exact hsame n (by omega) (by omega)
  let tu : ℕ → ℝ := fun n => (1 : ℝ) / weighted_window d w u n
  let tv : ℕ → ℝ := fun n => (1 : ℝ) / weighted_window d w v n
  have hprefix_eq :
      (∑ n ∈ Finset.range N, tu n) = ∑ n ∈ Finset.range N, tv n := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnlt : n < N := Finset.mem_range.mp hn
    have hnd : n + d ≤ k := by omega
    have hwindow_eq : weighted_window d w u n = weighted_window d w v n :=
      negative_window_eq_of_agree_below (d := d) (w := w) (u := u) (v := v)
        (N := k) (n := n) hagree_below_k hnd
    dsimp [tu, tv]
    rw [hwindow_eq]
  have hsum_gap_eq :
      |(∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w u n) -
          (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w v n)| =
        |tu N - tv N| := by
    dsimp [tu, tv] at hprefix_eq ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hprefix_eq]
    ring_nf
  have hu_window : weighted_window d w u N = C * (u k : ℝ) ^ r := by
    unfold weighted_window
    dsimp [C, r]
    have hfactor :=
      (Finset.prod_erase_mul (s := (Finset.univ : Finset (Fin d)))
        (f := fun j : Fin d => (u (N + j.val) : ℝ) ^ (w j))
        (a := jlast) (Finset.mem_univ jlast)).symm
    simpa [hjlast_index] using hfactor
  have hv_erase_eq :
      (∏ j ∈ (Finset.univ.erase jlast), (v (N + j.val) : ℝ) ^ (w j)) = C := by
    dsimp [C]
    apply Finset.prod_congr rfl
    intro j hj
    have hjne : j ≠ jlast := (Finset.mem_erase.mp hj).1
    have hlt : N + j.val < N + d := by
      have hjlt : j.val < d := j.isLt
      omega
    have hidx_ne : ¬ N + j.val = k := by
      intro hidx
      apply hjne
      apply Fin.ext
      omega
    have huv : u (N + j.val) = v (N + j.val) := hsame (N + j.val) hlt hidx_ne
    rw [huv]
  have hv_window : weighted_window d w v N = C * (v k : ℝ) ^ r := by
    unfold weighted_window
    dsimp [r]
    have hfactor :=
      (Finset.prod_erase_mul (s := (Finset.univ : Finset (Fin d)))
        (f := fun j : Fin d => (v (N + j.val) : ℝ) ^ (w j))
        (a := jlast) (Finset.mem_univ jlast)).symm
    rw [hfactor, hv_erase_eq]
    rw [hjlast_index]
  have hterminal_ratio :
      (w jlast : ℝ) ≤
        (B * (beta (N + jlast.val) : ℝ) ^ (w jlast + 1)) /
          weighted_window d w beta (N + 1) := by
    exact hlarge.trans (negative_condition_term_le_terminal_ratio
      (d := d) (w := w) (beta := beta) (gamma := gamma) (jlast := jlast)
      hjlast hadm N)
  have hD_pos : 0 < B * (beta (N + jlast.val) : ℝ) ^ (w jlast + 1) := by
    exact mul_pos hB_pos (pow_pos (by exact_mod_cast hbeta_pos (N + jlast.val)) _)
  have hratio_to_first :
      (w jlast : ℝ) /
          (B * (beta (N + jlast.val) : ℝ) ^ (w jlast + 1)) ≤
        (1 : ℝ) / weighted_window d w beta (N + 1) := by
    have hmul : (w jlast : ℝ) * weighted_window d w beta (N + 1) ≤
        B * (beta (N + jlast.val) : ℝ) ^ (w jlast + 1) := by
      rwa [le_div_iff₀ hwin_beta_next_pos] at hterminal_ratio
    rw [div_le_div_iff₀ hD_pos hwin_beta_next_pos]
    simpa using hmul
  have hcommon_bound : ∀ a : ℕ, beta k ≤ a →
      (w jlast : ℝ) / (C * (a : ℝ) ^ (w jlast + 1)) ≤
        (1 : ℝ) / weighted_window d w beta (N + 1) := by
    intro a hbeta_le_a
    have ha_pos_nat : 0 < a := lt_of_lt_of_le (hbeta_pos k) hbeta_le_a
    have ha_pos : 0 < (a : ℝ) := by exact_mod_cast ha_pos_nat
    have hbeta_le_a_real : (beta (N + jlast.val) : ℝ) ≤ (a : ℝ) := by
      rw [hjlast_index]
      exact_mod_cast hbeta_le_a
    have hpow_le :
        (beta (N + jlast.val) : ℝ) ^ (w jlast + 1) ≤ (a : ℝ) ^ (w jlast + 1) := by
      exact pow_le_pow_left₀ (by positivity) hbeta_le_a_real _
    have hden_le :
        B * (beta (N + jlast.val) : ℝ) ^ (w jlast + 1) ≤
          C * (a : ℝ) ^ (w jlast + 1) := by
      exact mul_le_mul hB_le_C hpow_le (pow_nonneg (by positivity) _) (le_of_lt hC_pos)
    have hleft_le :
        (w jlast : ℝ) / (C * (a : ℝ) ^ (w jlast + 1)) ≤
          (w jlast : ℝ) /
            (B * (beta (N + jlast.val) : ℝ) ^ (w jlast + 1)) := by
      exact div_le_div_of_nonneg_left (by positivity) hD_pos hden_le
    exact hleft_le.trans hratio_to_first
  have hterminal_gap : |tu N - tv N| ≤ (1 : ℝ) / weighted_window d w beta (N + 1) := by
    dsimp [tu, tv]
    rw [hu_window, hv_window]
    rcases hadj_step with huv | hvu
    · have huk_pos : 0 < u k := hu_pos k
      have hpow_gap := negative_inv_pow_succ_gap_le (a := u k) (r := w jlast) huk_pos
      have hscale :
          |(1 : ℝ) / (C * (u k : ℝ) ^ r) -
              (1 : ℝ) / (C * (v k : ℝ) ^ r)| =
            (1 / C) * |(1 : ℝ) / (u k : ℝ) ^ r -
              (1 : ℝ) / ((u k + 1 : ℕ) : ℝ) ^ r| := by
        rw [← huv]
        have hCne : C ≠ 0 := hC_pos.ne'
        have huk_ne : (u k : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt huk_pos
        have huk1_ne : ((u k + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (u k)
        have hinner :
            (1 : ℝ) / (C * (u k : ℝ) ^ r) -
                (1 : ℝ) / (C * ((u k + 1 : ℕ) : ℝ) ^ r) =
              (1 / C) * ((1 : ℝ) / (u k : ℝ) ^ r -
                (1 : ℝ) / ((u k + 1 : ℕ) : ℝ) ^ r) := by
          field_simp [hCne, huk_ne, huk1_ne, pow_ne_zero r huk_ne, pow_ne_zero r huk1_ne]
        rw [hinner, abs_mul, abs_of_pos (one_div_pos.mpr hC_pos)]
      calc
        |(1 : ℝ) / (C * (u k : ℝ) ^ r) - (1 : ℝ) / (C * (v k : ℝ) ^ r)|
            = (1 / C) * |(1 : ℝ) / (u k : ℝ) ^ r -
                (1 : ℝ) / ((u k + 1 : ℕ) : ℝ) ^ r| := hscale
        _ ≤ (1 / C) * ((w jlast : ℝ) / (u k : ℝ) ^ (w jlast + 1)) := by
          exact mul_le_mul_of_nonneg_left (by simpa [r] using hpow_gap) (by positivity)
        _ = (w jlast : ℝ) / (C * (u k : ℝ) ^ (w jlast + 1)) := by
          field_simp [hC_pos.ne']
        _ ≤ (1 : ℝ) / weighted_window d w beta (N + 1) :=
          hcommon_bound (u k) (hu_bounds k).1
    · have hvk_pos : 0 < v k := hv_pos k
      have hpow_gap := negative_inv_pow_succ_gap_le (a := v k) (r := w jlast) hvk_pos
      have hscale :
          |(1 : ℝ) / (C * (u k : ℝ) ^ r) -
              (1 : ℝ) / (C * (v k : ℝ) ^ r)| =
            (1 / C) * |(1 : ℝ) / ((v k + 1 : ℕ) : ℝ) ^ r -
              (1 : ℝ) / (v k : ℝ) ^ r| := by
        rw [← hvu]
        have hCne : C ≠ 0 := hC_pos.ne'
        have hvk_ne : (v k : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hvk_pos
        have hvk1_ne : ((v k + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (v k)
        have hinner :
            (1 : ℝ) / (C * ((v k + 1 : ℕ) : ℝ) ^ r) -
                (1 : ℝ) / (C * (v k : ℝ) ^ r) =
              (1 / C) * ((1 : ℝ) / ((v k + 1 : ℕ) : ℝ) ^ r -
                (1 : ℝ) / (v k : ℝ) ^ r) := by
          field_simp [hCne, hvk_ne, hvk1_ne, pow_ne_zero r hvk_ne, pow_ne_zero r hvk1_ne]
        rw [hinner, abs_mul, abs_of_pos (one_div_pos.mpr hC_pos)]
      calc
        |(1 : ℝ) / (C * (u k : ℝ) ^ r) - (1 : ℝ) / (C * (v k : ℝ) ^ r)|
            = (1 / C) * |(1 : ℝ) / ((v k + 1 : ℕ) : ℝ) ^ r -
                (1 : ℝ) / (v k : ℝ) ^ r| := hscale
        _ = (1 / C) * |(1 : ℝ) / (v k : ℝ) ^ r -
                (1 : ℝ) / ((v k + 1 : ℕ) : ℝ) ^ r| := by rw [abs_sub_comm]
        _ ≤ (1 / C) * ((w jlast : ℝ) / (v k : ℝ) ^ (w jlast + 1)) := by
          exact mul_le_mul_of_nonneg_left (by simpa [r] using hpow_gap) (by positivity)
        _ = (w jlast : ℝ) / (C * (v k : ℝ) ^ (w jlast + 1)) := by
          field_simp [hC_pos.ne']
        _ ≤ (1 : ℝ) / weighted_window d w beta (N + 1) :=
          hcommon_bound (v k) (hv_bounds k).1
  rw [hsum_gap_eq]
  exact hterminal_gap

@[blueprint "lem:negative-adjacent-grid-completion-overlap"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta_n\le\gamma_n$ be admissible integer intervals satisfying
    the summability, separation, and negative-growth hypotheses. Then there is a level
    $N_0$ such that, whenever $N\ge N_0$ and two admissible positive sequences are
    adjacent at the terminal coordinate of the level-$N$ completion band, their level-$N$
    negative completion intervals intersect. Here terminal adjacency means that the two
    prefixes below $N+d$ differ by one unit in the unique coordinate $k$ satisfying
    $k+1=N+d$ and agree at all other coordinates below $N+d$; in particular, the two
    sequences agree below $N$. -/)
  (proof := /-- Let $j_*$ be the last element of $\operatorname{Fin}(d)$. Since
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,N)\to\infty$, there is
    $N_0$ such that for every $N\ge N_0$ this term is at least $w_{j_*}$. For such an
    $N$, \cref{lem:negative-terminal-partial-sum-gap-le-first-tail} shows that terminal
    adjacency bounds the absolute difference of the two finite left endpoints by the
    first shifted lower-window reciprocal. By
    \cref{lem:negative-lower-tail-first-term-le}, that first reciprocal is at most the
    lower all-ones tail in \cref{def:weighted-tail}. This tail is non-negative, so
    \cref{lem:negative-icc-overlap-of-abs-sub-le} applied to the two closed intervals in
    \cref{def:negative-completion-interval} gives a common point of the two level-$N$
    negative completion intervals. -/)
  (title := /-- Overlap for terminal-adjacent negative completion intervals -/)
  (latexEnv := "lemma")]
lemma negative_adjacent_grid_completion_overlap
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    exists N0 : Nat,
      forall N : Nat, N0 <= N ->
        forall u v : Nat -> Nat,
          positive_nat_seq u ->
          positive_nat_seq v ->
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
          (exists k : Nat,
            N <= k /\
            k + 1 = N + d /\
            ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
            (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
            exists t : Real,
              (negative_completion_interval d w beta gamma N u) t /\
              (negative_completion_interval d w beta gamma N v) t := by
  classical
  let jlast : Fin d := ⟨d - 1, by omega⟩
  have hjlast : jlast.val + 1 = d := by
    dsimp [jlast]
    omega
  have hlarge_eventually :
      ∀ᶠ N : ℕ in Filter.atTop,
        (w jlast : ℝ) ≤ negative_condition_term d w beta gamma N :=
    hcond.eventually_ge_atTop (w jlast : ℝ)
  rcases Filter.eventually_atTop.1 hlarge_eventually with ⟨N0, hN0⟩
  refine ⟨N0, ?_⟩
  intro N hN u v hu_pos hv_pos hu_bounds hv_bounds hadj
  let Su : ℝ := ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w u n
  let Sv : ℝ := ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w v n
  let T : ℝ := weighted_tail d w beta (fun _ : ℕ => 1) N
  have hbeta_pos : positive_nat_seq beta := hadm.1
  have htail_nonneg : 0 ≤ T := by
    dsimp [T]
    rw [weighted_tail]
    have hwin_beta_pos : ∀ n : ℕ, 0 < weighted_window d w beta n := by
      intro n
      unfold weighted_window
      refine Finset.prod_pos ?_
      intro j hj
      have hpos : 0 < (beta (n + j.val) : ℝ) := by
        exact_mod_cast hbeta_pos (n + j.val)
      exact pow_pos hpos (w j)
    exact tsum_nonneg (fun m : ℕ => by
      exact div_nonneg (by norm_num) (le_of_lt (hwin_beta_pos (N + 1 + m))))
  have hgap_first : |Su - Sv| ≤ (1 : ℝ) / weighted_window d w beta (N + 1) := by
    dsimp [Su, Sv]
    exact negative_terminal_partial_sum_gap_le_first_tail
      (d := d) (w := w) (beta := beta) (gamma := gamma) (u := u) (v := v)
      (N := N) (jlast := jlast) hjlast hlast hadm (hN0 N hN)
      hu_pos hv_pos hu_bounds hv_bounds hadj
  have hfirst_tail : (1 : ℝ) / weighted_window d w beta (N + 1) ≤ T := by
    dsimp [T]
    exact negative_lower_tail_first_term_le (d := d) (w := w) (beta := beta)
      hbeta_pos hsum N
  have hgap_tail : |Su - Sv| ≤ T := hgap_first.trans hfirst_tail
  have hoverlap := negative_icc_overlap_of_abs_sub_le (L1 := Su) (L2 := Sv) (T := T)
    htail_nonneg hgap_tail
  simpa [negative_completion_interval, Su, Sv, T] using hoverlap

@[blueprint "lem:negative-finite-overlap-chain-contains-interval"
  (statement := /-- Let $r\in\mathbb N$, let $\rho>0$, and let
    $I_m=[L_m,R_m]$ for $0\le m\le r$ be nonempty closed real intervals. If consecutive
    intervals intersect and $L_0+\rho\le R_r$, then the union of the chain contains a
    closed interval of length at least $\rho$. -/)
  (proof := /-- Prove by induction on $n\le r$ that every real number $z$ satisfying
    $L_0\le z\le R_n$ lies in one of the intervals $I_m$ with $m\le n$. The case $n=0$
    is immediate. For the step from $n$ to $n+1$, take a point
    $t\in I_n\cap I_{n+1}$. If $z\le R_n$, the induction hypothesis applies. Otherwise
    $R_n<z$; since $L_{n+1}\le t\le R_n$, this gives $L_{n+1}\le z$, and together with
    $z\le R_{n+1}$ it shows that $z\in I_{n+1}$. Applying the induction statement at
    $n=r$, choose $x=L_0$ and $y=L_0+\rho$. The span hypothesis gives $y\le R_r$, so
    every point of $[x,y]$ is covered by one interval in the chain, and $x+\rho=y$. -/)
  (title := /-- A chained finite interval cover contains a controlled interval -/)
  (latexEnv := "lemma")]
lemma negative_finite_overlap_chain_contains_interval :
    forall (r : Nat) (left right : Nat -> Real) (rho : Real),
      0 < rho ->
      (forall m : Nat, m <= r -> left m <= right m) ->
      (forall m : Nat, m < r ->
        exists t : Real,
          Set.Icc (left m) (right m) t /\
          Set.Icc (left (m + 1)) (right (m + 1)) t) ->
      left 0 + rho <= right r ->
        exists x y : Real,
          x + rho <= y /\
          (forall z : Real,
            Set.Icc x y z ->
              exists m : Nat, m <= r /\ Set.Icc (left m) (right m) z) := by
  intro r left right rho hrho hnonempty hoverlap hspan
  have hcover :
      forall n : Nat, n <= r ->
        forall z : Real, left 0 <= z -> z <= right n ->
          exists m : Nat, m <= n /\ Set.Icc (left m) (right m) z := by
    intro n
    induction n with
    | zero =>
        intro hn z hzleft hzright
        exact ⟨0, le_rfl, hzleft, hzright⟩
    | succ n ih =>
        intro hn z hzleft hzright
        by_cases hz : z <= right n
        · rcases ih (Nat.le_trans (Nat.le_succ n) hn) z hzleft hz with ⟨m, hm, hmem⟩
          exact ⟨m, Nat.le_trans hm (Nat.le_succ n), hmem⟩
        · have hnr : n < r := Nat.lt_of_succ_le hn
          rcases hoverlap n hnr with ⟨t, ht, ht_succ⟩
          have hright_lt : right n < z := lt_of_not_ge hz
          have hleft_succ : left (n + 1) <= z :=
            le_trans ht_succ.1 (le_trans ht.2 (le_of_lt hright_lt))
          exact ⟨n + 1, le_rfl, hleft_succ, hzright⟩
  refine ⟨left 0, left 0 + rho, ?_, ?_⟩
  · exact le_rfl
  · intro z hz
    exact hcover r le_rfl z hz.1 (le_trans hz.2 hspan)

@[blueprint "lem:negative-full-prefix-adjacent-bridge-terminal-case"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible intervals
    satisfying the summability, separation, and negative-growth hypotheses. Then there is
    $N_0\in\mathbb N$ such that, for every $N\ge N_0$ and every positive bounded
    sequences $u,v:\mathbb N\to\mathbb N$, terminal adjacency below $N+d$ implies that
    $u$ and $v$ are joined by a chain of length one whose two level-$N$ negative
    completion intervals intersect. -/)
  (proof := /-- Apply \cref{lem:negative-adjacent-grid-completion-overlap} to obtain a
    threshold $N_0$ for terminal-adjacent overlap. For $N\ge N_0$, the lemma gives a
    common point of the level-$N$ negative completion intervals of $u$ and $v$. Taking
    the chain $c_0=u$, $c_1=v$ gives the required finite chain; its two vertices are
    positive and bounded by the hypotheses on $u$ and $v$, and the only consecutive
    overlap is exactly the common point supplied by the terminal-overlap lemma. -/)
  (title := /-- Terminal adjacent full-prefix bridge -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_terminal_case
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    exists N0 : Nat,
      forall N : Nat, N0 <= N ->
        forall u v : Nat -> Nat,
          positive_nat_seq u ->
          positive_nat_seq v ->
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
          (exists k : Nat,
            N <= k /\
            k + 1 = N + d /\
            ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
            (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
            exists r : Nat,
              exists chain : Nat -> Nat -> Nat,
                chain 0 = u /\
                chain r = v /\
                (forall m : Nat, m <= r ->
                  positive_nat_seq (chain m) /\
                  (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
                forall m : Nat, m < r ->
                  exists t : Real,
                    (negative_completion_interval d w beta gamma N (chain m)) t /\
                    (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  rcases negative_adjacent_grid_completion_overlap (d := d) (w := w) (beta := beta)
      (gamma := gamma) hd hlast hadm hsum hsep hcond with ⟨N0, hN0⟩
  refine ⟨N0, ?_⟩
  intro N hN u v hu_pos hv_pos hu_bounds hv_bounds hterm
  rcases hN0 N hN u v hu_pos hv_pos hu_bounds hv_bounds hterm with ⟨t, htu, htv⟩
  let chain : Nat -> Nat -> Nat := fun m => if m = 0 then u else v
  refine ⟨1, chain, ?_, ?_, ?_, ?_⟩
  · simp [chain]
  · simp [chain]
  · intro m hm
    by_cases hm0 : m = 0
    · subst m
      simpa [chain] using
        (show positive_nat_seq u /\
            (forall n : Nat, beta n <= u n /\ u n <= gamma n) from ⟨hu_pos, hu_bounds⟩)
    · have hm1 : m = 1 := by omega
      subst m
      simpa [chain] using
        (show positive_nat_seq v /\
            (forall n : Nat, beta n <= v n /\ v n <= gamma n) from ⟨hv_pos, hv_bounds⟩)
  · intro m hm
    have hm0 : m = 0 := by omega
    subst m
    refine ⟨t, ?_, ?_⟩
    · simpa [chain] using htu
    · simpa [chain] using htv

@[blueprint "lem:negative-full-prefix-single-overlap-chain-local"
  (statement := /-- Let $N\in\mathbb N$, and let $u,v:\mathbb N\to\mathbb N$ be positive
    sequences satisfying $\beta_n\le u_n,v_n\le\gamma_n$ for every $n$. If the
    level-$N$ negative completion intervals attached to $u$ and $v$ have a common point,
    then there is a chain of length one from $u$ to $v$ whose two vertices are positive,
    satisfy the same coordinatewise bounds, and whose only consecutive pair has
    intersecting level-$N$ negative completion intervals. -/)
  (proof := /-- Choose a point in the intersection of the two level-$N$ intervals from
    the hypothesis. Define $c_0=u$ and $c_m=v$ for every $m\ne0$. The endpoint
    identities are immediate from this definition. If $m\le1$, then either $m=0$, in
    which case the positivity and coordinatewise bounds are those of $u$, or $m=1$, in
    which case they are those of $v$; this is exactly
    \cref{def:positive-nat-seq} together with the stated bounds. For the only index
    $m<1$, namely $m=0$, the chosen common point proves the required intersection of
    the two \cref{def:negative-completion-interval} sets. -/)
  (title := /-- One-step chain from a direct interval overlap -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_single_overlap_chain_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    {u v : Nat -> Nat}
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hoverlap : exists t : Real,
      (negative_completion_interval d w beta gamma N u) t /\
      (negative_completion_interval d w beta gamma N v) t) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  rcases hoverlap with ⟨t, htu, htv⟩
  let chain : Nat -> Nat -> Nat := fun m => if m = 0 then u else v
  refine ⟨1, chain, ?_, ?_, ?_, ?_⟩
  · simp [chain]
  · simp [chain]
  · intro m hm
    by_cases hm0 : m = 0
    · subst m
      simpa [chain] using
        (show positive_nat_seq u /\
            (forall n : Nat, beta n <= u n /\ u n <= gamma n) from ⟨hu_pos, hu_bounds⟩)
    · have hm1 : m = 1 := by omega
      subst m
      simpa [chain] using
        (show positive_nat_seq v /\
            (forall n : Nat, beta n <= v n /\ v n <= gamma n) from ⟨hv_pos, hv_bounds⟩)
  · intro m hm
    have hm0 : m = 0 := by omega
    subst m
    refine ⟨t, ?_, ?_⟩
    · simpa [chain] using htu
    · simpa [chain] using htv

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-finite-gap-one"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible intervals
    satisfying the summability, separation, and negative-growth hypotheses. Then there
    is $N_0\in\mathbb N$ such that, for every $N\ge N_0$ and every two positive bounded
    sequences $u,v:\mathbb N\to\mathbb N$ which agree below $N$, either their level-$N$
    negative completion intervals intersect, or the absolute difference of their finite
    weighted partial sums through $N$ is less than $1$. -/)
  (proof := /-- Apply \cref{lem:negative-finite-gap-control} with
    $\epsilon=1$. Since $1>0$, the threshold and conclusion supplied by that lemma are
    exactly the displayed fixed-error finite-gap alternative. -/)
  (title := /-- Unit finite-gap control for nonterminal bridge assembly -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_finite_gap_one
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    exists N0 : Nat,
      forall N : Nat, N0 <= N ->
        forall u v : Nat -> Nat,
          positive_nat_seq u ->
          positive_nat_seq v ->
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
          (forall n : Nat, n < N -> u n = v n) ->
            (exists t : Real,
              (negative_completion_interval d w beta gamma N u) t /\
              (negative_completion_interval d w beta gamma N v) t) \/
            |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
                (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
              (1 : Real) := by
  simpa using
    (negative_finite_gap_control (d := d) (w := w) (beta := beta) (gamma := gamma)
      hd hlast hadm hsum hsep hcond (1 : Real) (by norm_num))

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-overlap-step"
  (statement := /-- If the direct-overlap converter is available at level $N$, then any
    positive bounded pair whose level-$N$ negative completion intervals intersect has
    the required finite positive bounded overlap chain. -/)
  (proof := /-- Apply the supplied direct-overlap converter to the two sequences and
    the given intersection of their level-$N$ negative completion intervals. -/)
  (title := /-- Direct-overlap bridge step at a fixed level -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_overlap_step
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hsingleOverlap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists t : Real,
        (negative_completion_interval d w beta gamma N u) t /\
        (negative_completion_interval d w beta gamma N v) t) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (u v : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hoverlap : exists t : Real,
      (negative_completion_interval d w beta gamma N u) t /\
      (negative_completion_interval d w beta gamma N v) t) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  exact hsingleOverlap u v hu_pos hv_pos hu_bounds hv_bounds hoverlap

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-completion-interval-eq-of-agree-prefix-local"
  (statement := /-- If two auxiliary sequences agree at every coordinate below $N+d$,
    then their level-$N$ negative completion intervals are equal. -/)
  (proof := /-- For every $n\in\operatorname{range}(N+1)$, the window beginning at $n$
    uses only coordinates below $N+d$. The prefix agreement and
    \cref{lem:negative-window-eq-of-agree-below} identify the corresponding weighted
    windows, so the finite left endpoints in \cref{def:negative-completion-interval}
    are equal. The right endpoints have the same lower tail, hence the two intervals are
    identical. -/)
  (title := /-- Local completion-interval equality from prefix agreement -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_completion_interval_eq_of_agree_prefix_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    {N : Nat} {u v : Nat -> Nat}
    (hagree : forall n : Nat, n < N + d -> u n = v n) :
    negative_completion_interval d w beta gamma N u =
      negative_completion_interval d w beta gamma N v := by
  have hwin : forall n : Nat, n ∈ Finset.range (N + 1) ->
      weighted_window d w u n = weighted_window d w v n := by
    intro n hn
    have hnlt : n < N + 1 := by
      simpa [Finset.mem_range] using hn
    have hnle : n + d <= N + d := by
      omega
    exact negative_window_eq_of_agree_below (d := d) (w := w) (u := u) (v := v)
      (N := N + d) (n := n) hagree hnle
  have hsum :
      (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) =
        (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n) := by
    refine Finset.sum_congr rfl ?_
    intro n hn
    rw [hwin n hn]
  unfold negative_completion_interval
  rw [hsum]

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-weighted-tail-nonneg-local"
  (statement := /-- If $\beta,\gamma:\mathbb N\to\mathbb N$ are interval-admissible,
    then the all-ones weighted tail formed from $\beta$ is non-negative at every level
    $N$. -/)
  (proof := /-- By \cref{def:interval-admissible}, every value of $\beta$ is positive.
    Hence every factor in each \cref{def:weighted-window} is positive, so each summand
    in the all-ones tail from \cref{def:weighted-tail} is non-negative. The infinite sum
    of non-negative real terms is therefore non-negative. -/)
  (title := /-- Local non-negativity of the lower weighted tail -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_weighted_tail_nonneg_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hadm : interval_admissible beta gamma) (N : Nat) :
    0 <= weighted_tail d w beta (fun _ : Nat => 1) N := by
  rw [weighted_tail]
  have hbeta_pos : positive_nat_seq beta := hadm.1
  have hwin_beta_pos : forall n : Nat, 0 < weighted_window d w beta n := by
    intro n
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    have hpos : 0 < (beta (n + j.val) : Real) := by
      exact_mod_cast hbeta_pos (n + j.val)
    exact pow_pos hpos (w j)
  exact tsum_nonneg (fun m : Nat => by
    exact div_nonneg (by norm_num) (le_of_lt (hwin_beta_pos (N + 1 + m))))

@[blueprint "lem:negative-full-prefix-lower-tail-positive"
  (statement := /-- Let $d\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$, and
    let $\beta,\gamma:\mathbb N\to\mathbb N$ be interval-admissible. If the reciprocal
    lower weighted-window sequence
    $(\operatorname{weighted\_window}(d,w,\beta,n))^{-1}$ is summable, then for every
    level $N$ the all-ones lower weighted tail
    $\operatorname{weighted\_tail}(d,w,\beta,1,N)$ is strictly positive. -/)
  (proof := /-- By \cref{def:interval-admissible, def:positive-nat-seq}, the
    admissibility hypothesis makes $\beta$ a positive integer sequence. By
    \cref{def:weighted-window}, every lower weighted window is a product of positive
    real powers, so every all-ones lower-tail summand is strictly positive. The
    summability hypothesis gives summability of each shifted lower tail. The infinite
    sum of a summable non-negative sequence with a strictly positive term is strictly
    positive, and after unfolding \cref{def:weighted-tail} this sum is precisely the
    level-$N$ lower tail. -/)
  (title := /-- Positivity of the lower weighted tail -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_lower_tail_positive
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (N : Nat) :
    0 < weighted_tail d w beta (fun _ : Nat => 1) N := by
  have hbeta_pos : positive_nat_seq beta := hadm.1
  have hwin_pos : forall n : Nat, 0 < weighted_window d w beta n := by
    intro n
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    have hpos : 0 < (beta (n + j.val) : Real) := by
      exact_mod_cast hbeta_pos (n + j.val)
    exact pow_pos hpos (w j)
  have htail_summable : Summable (fun m : Nat =>
      (1 : Real) / weighted_window d w beta (N + 1 + m)) := by
    have hshift : Summable (fun m : Nat =>
        Inv.inv (weighted_window d w beta (m + (N + 1)))) := by
      exact (summable_nat_add_iff
        (f := fun n : Nat => Inv.inv (weighted_window d w beta n)) (N + 1)).2 hsum
    simpa [one_div, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hshift
  have hpositive_tail :
      0 < ∑' m : Nat, (1 : Real) / weighted_window d w beta (N + 1 + m) := by
    refine htail_summable.tsum_pos ?_ 0 ?_
    · intro m
      exact le_of_lt (div_pos zero_lt_one (hwin_pos (N + 1 + m)))
    · exact div_pos zero_lt_one (hwin_pos (N + 1 + 0))
  simpa [weighted_tail] using hpositive_tail

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-agree-prefix-overlap-chain-local"
  (statement := /-- Assume that $\beta,\gamma$ are interval-admissible and that direct
    intersection of level-$N$ negative completion intervals can be converted into a
    finite positive $\beta,\gamma$-bounded overlap chain. If positive
    $\beta,\gamma$-bounded sequences $u$ and $v$ agree at every coordinate below $N+d$,
    then such an overlap chain joins $u$ to $v$. -/)
  (proof := /-- By
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-completion-interval-eq-of-agree-prefix-local},
    the two level-$N$ completion intervals are equal. By
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-weighted-tail-nonneg-local},
    this common interval is nonempty, containing its left endpoint. The direct-overlap
    converter then gives the required finite positive bounded overlap chain. -/)
  (title := /-- Local chain for sequences with the same relevant prefix -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_agree_prefix_overlap_chain_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hadm : interval_admissible beta gamma)
    (hsingleOverlap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists t : Real,
        (negative_completion_interval d w beta gamma N u) t /\
        (negative_completion_interval d w beta gamma N v) t) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (u v : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hagree : forall n : Nat, n < N + d -> u n = v n) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  refine hsingleOverlap u v hu_pos hv_pos hu_bounds hv_bounds ?_
  have hinterval_eq :=
    negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_completion_interval_eq_of_agree_prefix_local
      (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N) (u := u) (v := v)
      hagree
  have htail_nonneg :=
    negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_weighted_tail_nonneg_local
      (d := d) (w := w) (beta := beta) (gamma := gamma) hadm N
  let L : Real := ∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n
  have hmemu : (negative_completion_interval d w beta gamma N u) L := by
    dsimp [negative_completion_interval, L]
    exact ⟨le_rfl, le_add_of_nonneg_right htail_nonneg⟩
  refine ⟨L, hmemu, ?_⟩
  simpa [hinterval_eq] using hmemu

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-same-prefix-bridge-local"
  (statement := /-- Fix $d$, $w : \operatorname{Fin}(d)\to\mathbb N$,
    $\beta,\gamma : \mathbb N\to\mathbb N$, and $N$. If $\beta,\gamma$ are
    interval-admissible and every positive $\beta,\gamma$-bounded pair with
    intersecting level-$N$ negative completion intervals admits a positive
    $\beta,\gamma$-bounded overlap chain, then every positive $\beta,\gamma$-bounded
    pair agreeing at all coordinates below $N+d$ admits such an overlap chain. -/)
  (proof := /-- Apply
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-agree-prefix-overlap-chain-local}
    to the two sequences and to their agreement below $N+d$. -/)
  (title := /-- Same-prefix bridge for the no-direct-overlap core -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_same_prefix_bridge_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hadm : interval_admissible beta gamma)
    (hsingleOverlap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists t : Real,
        (negative_completion_interval d w beta gamma N u) t /\
        (negative_completion_interval d w beta gamma N v) t) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (u v : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hprefix : forall n : Nat, n < N + d -> u n = v n) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  exact negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_agree_prefix_overlap_chain_local
    (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
    hadm hsingleOverlap u v hu_pos hv_pos hu_bounds hv_bounds hprefix

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-terminal-bridge-local"
  (statement := /-- Fix $d$, $w : \operatorname{Fin}(d)\to\mathbb N$,
    $\beta,\gamma : \mathbb N\to\mathbb N$, and $N$. If every positive
    $\beta,\gamma$-bounded terminal-adjacent pair, with adjacency at some $k$ satisfying
    $N\le k$ and $k+1=N+d$ and agreement at all other coordinates below $N+d$, has a
    positive $\beta,\gamma$-bounded overlap chain, then any given pair satisfying these
    hypotheses has such a chain. -/)
  (proof := /-- Apply the supplied terminal-adjacent bridge hypothesis to the two
    given positive bounded sequences and to the displayed terminal-adjacency witness. -/)
  (title := /-- Terminal-adjacent bridge for the no-direct-overlap core -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_terminal_bridge_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hterminalBridge : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        N <= k /\
        k + 1 = N + d /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (u v : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hterminal : exists k : Nat,
      N <= k /\
      k + 1 = N + d /\
      ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
      (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  exact hterminalBridge u v hu_pos hv_pos hu_bounds hv_bounds hterminal

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-direct-overlap-chain-local"
  (statement := /-- Fix $d$, $w$, $\beta$, $\gamma$, and $N$. If $u$ and $v$ are
    positive $\beta,\gamma$-bounded sequences whose level-$N$ negative completion
    intervals intersect, then there is a finite positive $\beta,\gamma$-bounded overlap
    chain from $u$ to $v$. -/)
  (proof := /-- Take the chain of length one whose entries are $u$ and $v$. The endpoint
    conditions, positivity and boundedness of the two chain members, and the only
    consecutive-overlap condition are exactly the displayed hypotheses. -/)
  (title := /-- Length-one chain from direct interval overlap -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_direct_overlap_chain_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (u v : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hoverlap : exists t : Real,
      (negative_completion_interval d w beta gamma N u) t /\
      (negative_completion_interval d w beta gamma N v) t) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  refine ⟨1, (fun m : Nat => if m = 0 then u else v), ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro m hm
    have hm_cases : m = 0 ∨ m = 1 := by omega
    rcases hm_cases with rfl | rfl
    · simpa using (show positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) from ⟨hu_pos, hu_bounds⟩)
    · simpa using (show positive_nat_seq v /\
        (forall n : Nat, beta n <= v n /\ v n <= gamma n) from ⟨hv_pos, hv_bounds⟩)
  · intro m hm
    have hm0 : m = 0 := by omega
    subst m
    simpa using hoverlap

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-finite-gap-chain-or-small-gap-local"
  (statement := /-- Fix $d$, $w$, $\beta$, $\gamma$, and $N$. Assume the fixed-level
    finite-gap dichotomy. For any positive $\beta,\gamma$-bounded pair $u,v$ agreeing
    below $N$, either there is a finite positive $\beta,\gamma$-bounded overlap chain
    from $u$ to $v$, or their level-$N$ weighted partial sums differ by less than $1$. -/)
  (proof := /-- Apply the fixed-level finite-gap dichotomy. In the interval-overlap
    branch, convert the direct intersection into a length-one overlap chain by
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-direct-overlap-chain-local};
    in the other branch, keep the small-gap conclusion. -/)
  (title := /-- Finite-gap dichotomy as chain or small gap -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_finite_gap_chain_or_small_gap_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hfiniteGap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N -> u n = v n) ->
        (exists t : Real,
          (negative_completion_interval d w beta gamma N u) t /\
          (negative_completion_interval d w beta gamma N v) t) \/
        |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
            (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
          (1 : Real))
    (u v : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hagree : forall n : Nat, n < N -> u n = v n) :
    (exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t) \/
      |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
          (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
        (1 : Real) := by
  rcases hfiniteGap u v hu_pos hv_pos hu_bounds hv_bounds hagree with hoverlap | hsmall
  · exact Or.inl
      (negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_direct_overlap_chain_local
        (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
        u v hu_pos hv_pos hu_bounds hv_bounds hoverlap)
  · exact Or.inr hsmall

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-same-prefix-chain-local"
  (statement := /-- Fix $d$, $w$, $\beta$, $\gamma$, and $N$. Assume a bridge for every
    positive $\beta,\gamma$-bounded pair agreeing below $N+d$. Then any particular
    positive $\beta,\gamma$-bounded pair agreeing below $N+d$ has a finite positive
    $\beta,\gamma$-bounded overlap chain. -/)
  (proof := /-- Apply the assumed same-prefix bridge to the displayed pair and its
    positivity, boundedness, and agreement hypotheses. -/)
  (title := /-- Same-prefix chain case for finite-band assembly -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_same_prefix_chain_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hsamePrefixBridge : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N + d -> u n = v n) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (u v : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hprefix : forall n : Nat, n < N + d -> u n = v n) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  exact hsamePrefixBridge u v hu_pos hv_pos hu_bounds hv_bounds hprefix

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-terminal-adjacent-chain-local"
  (statement := /-- Fix $d$, $w$, $\beta$, $\gamma$, and $N$. Assume a bridge for every
    positive $\beta,\gamma$-bounded terminal-adjacent pair with adjacency coordinate
    $k$ satisfying $N\le k$ and $k+1=N+d$. Then any particular positive
    $\beta,\gamma$-bounded pair satisfying this terminal-adjacency condition has a
    finite positive $\beta,\gamma$-bounded overlap chain. -/)
  (proof := /-- Apply the assumed terminal-adjacent bridge to the displayed pair and its
    positivity, boundedness, and terminal-adjacency witness. -/)
  (title := /-- Terminal-adjacent chain case for finite-band assembly -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_terminal_adjacent_chain_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hterminalStep : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        N <= k /\
        k + 1 = N + d /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (u v : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hterminal : exists k : Nat,
      N <= k /\
      k + 1 = N + d /\
      ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
      (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  exact hterminalStep u v hu_pos hv_pos hu_bounds hv_bounds hterminal

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-beta-bounds-local"
  (statement := /-- Fix $d\in\mathbb N$, $\beta,\gamma:\mathbb N\to\mathbb N$, and
    $N\in\mathbb N$. If the terminal band contains low and high endpoint sequences
    which are positive and $\beta,\gamma$-bounded, with the low endpoint equal to
    $\beta$ at the terminal coordinate and equal to $\beta$ at every other coordinate,
    then $\beta$ is positive and satisfies $\beta(n)\le\gamma(n)$ for every
    $n\in\mathbb N$. -/)
  (proof := /-- Take the low endpoint sequence supplied by the terminal band. Its
    membership in the band gives positivity and the upper $\gamma$-bound at every
    coordinate. At the terminal coordinate, the endpoint condition identifies it with
    $\beta$; at every other coordinate, the endpoint agreement condition identifies it
    with $\beta$. Rewriting the positivity and upper-bound facts through these
    coordinatewise identities gives the asserted positivity and boundedness of
    $\beta$. -/)
  (title := /-- Lower endpoint bounds extracted from the terminal band -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_beta_bounds_local
    {d : Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hterminalBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N + d - 1 -> u n = beta n) /\
        (forall n : Nat, N + d <= n -> u n = beta n)) /\
      (exists u_low u_high : Nat -> Nat,
        G u_low /\ G u_high /\
        u_low (N + d - 1) = beta (N + d - 1) /\
        u_high (N + d - 1) = gamma (N + d - 1) /\
        (forall n : Nat, Not (n = N + d - 1) ->
          u_low n = beta n /\ u_high n = beta n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k + 1 = N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n) :
    positive_nat_seq beta /\
      (forall n : Nat, beta n <= beta n /\ beta n <= gamma n) := by
  rcases hterminalBand with ⟨G, hGfinite, hGmem, hendpoints, hGconn⟩
  rcases hendpoints with
    ⟨u_low, u_high, hu_low_G, hu_high_G, hu_low_terminal, hu_high_terminal,
      hu_low_other⟩
  rcases hGmem u_low hu_low_G with
    ⟨hu_low_pos, hu_low_bounds, hu_low_prefix, hu_low_tail⟩
  constructor
  · intro n
    by_cases hn : n = N + d - 1
    · subst n
      simpa [hu_low_terminal] using hu_low_pos (N + d - 1)
    · have h_eq : u_low n = beta n := (hu_low_other n hn).1
      simpa [h_eq] using hu_low_pos n
  · intro n
    constructor
    · exact le_rfl
    · by_cases hn : n = N + d - 1
      · subst n
        simpa [hu_low_terminal] using (hu_low_bounds (N + d - 1)).2
      · have h_eq : u_low n = beta n := (hu_low_other n hn).1
        simpa [h_eq] using (hu_low_bounds n).2

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-chain-trans-local"
  (statement := /-- Fix $d$, $w$, $\beta$, $\gamma$, and $N$. If there is a finite
    positive $\beta,\gamma$-bounded overlap chain from $u$ to $v$, and another such
    chain from $v$ to $z$, then there is a finite positive $\beta,\gamma$-bounded
    overlap chain from $u$ to $z$. -/)
  (proof := /-- Let the first chain have length $r_1$ and the second length $r_2$.
    Define the concatenated chain of length $r_1+r_2$ by using the first chain before
    time $r_1$ and the shifted second chain from time $r_1$ onward. The initial and
    terminal identities follow from the endpoint identities of the two input chains,
    with the case $r_1=0$ using $u=v$. Positivity and the coordinatewise bounds are
    inherited from whichever input chain supplies the displayed vertex. Consecutive
    overlaps are inherited from the first chain before the joining time, from the
    second chain after the joining time, and at the joining time from the equality of
    the first terminal vertex with the second initial vertex. -/)
  (title := /-- Transitivity of finite overlap chains -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_chain_trans_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    {u v z : Nat -> Nat}
    (hleft : exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hright : exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = v /\
        chain r = z /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = z /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  classical
  rcases hleft with ⟨r1, chain1, hchain10, hchain1r, hchain1_good, hchain1_overlap⟩
  rcases hright with ⟨r2, chain2, hchain20, hchain2r, hchain2_good, hchain2_overlap⟩
  let chain : Nat -> Nat -> Nat := fun m => if m < r1 then chain1 m else chain2 (m - r1)
  refine ⟨r1 + r2, chain, ?_, ?_, ?_, ?_⟩
  · by_cases hr1pos : 0 < r1
    · simpa [chain, hr1pos] using hchain10
    · have hr10 : r1 = 0 := by omega
      have huv : u = v := by
        calc
          u = chain1 0 := hchain10.symm
          _ = chain1 r1 := by rw [hr10]
          _ = v := hchain1r
      simpa [chain, hr1pos, hr10, huv] using hchain20
  · have hend_left : ¬ r1 + r2 < r1 := by omega
    have hsub : r1 + r2 - r1 = r2 := by omega
    simpa [chain, hend_left, hsub] using hchain2r
  · intro m hm
    by_cases hm_left : m < r1
    · simpa [chain, hm_left] using hchain1_good m (le_of_lt hm_left)
    · have hm_right : m - r1 <= r2 := by omega
      simpa [chain, hm_left] using hchain2_good (m - r1) hm_right
  · intro m hm
    by_cases hm_left : m < r1
    · rcases hchain1_overlap m hm_left with ⟨t, ht_left, ht_right⟩
      by_cases hnext_left : m + 1 < r1
      · refine ⟨t, ?_, ?_⟩
        · simpa [chain, hm_left] using ht_left
        · simpa [chain, hnext_left] using ht_right
      · have hnext_eq : m + 1 = r1 := by omega
        have hsub_zero : m + 1 - r1 = 0 := by omega
        have hjoin : chain1 (m + 1) = chain2 0 := by
          rw [hnext_eq, hchain1r, hchain20]
        refine ⟨t, ?_, ?_⟩
        · simpa [chain, hm_left] using ht_left
        · simpa [chain, hnext_left, hsub_zero, hjoin] using ht_right
    · have hnext_right : ¬ m + 1 < r1 := by omega
      have hm_index : m - r1 < r2 := by omega
      have hsub_succ : m + 1 - r1 = (m - r1) + 1 := by omega
      rcases hchain2_overlap (m - r1) hm_index with ⟨t, ht_left, ht_right⟩
      refine ⟨t, ?_, ?_⟩
      · simpa [chain, hm_left] using ht_left
      · simpa [chain, hnext_right, hsub_succ] using ht_right

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-lifted-representative-path-frontier-zero-chain-local"
  (statement := /-- Fix $d$, $w$, $\beta$, $\gamma$, and $N$. If $x$ is positive and
    $\beta,\gamma$-bounded, then the length-zero chain whose only vertex is $x$ is a
    finite positive $\beta,\gamma$-bounded overlap chain from $x$ to itself. -/)
  (proof := /-- Take chain length $0$ and take every chain vertex to be $x$. The two
    endpoint identities are immediate, every displayed vertex is $x$, and there is no
    consecutive-overlap condition because there is no index $m<0$. -/)
  (title := /-- Length-zero overlap chain -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_lifted_representative_path_frontier_zero_chain_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (x : Nat -> Nat)
    (hx_pos : positive_nat_seq x)
    (hx_bounds : forall n : Nat, beta n <= x n /\ x n <= gamma n) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = x /\
        chain r = x /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  refine ⟨0, (fun _ : Nat => x), rfl, rfl, ?_, ?_⟩
  · intro m hm
    exact ⟨hx_pos, hx_bounds⟩
  · intro m hm
    omega

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-lifted-representative-path-frontier-nonterminal-small-gap-step-chain-local"
  (statement := /-- Fix $d$, $w$, $\beta$, $\gamma$, and $N$. Assume there is a finite
    set $H$ of positive $\beta,\gamma$-bounded sequences whose members agree with
    $\beta$ at every coordinate below $N+d-1$ and at every coordinate from $N+d$ onward;
    assume further that $H$ contains representatives with terminal coordinate
    $\beta(N+d-1)$ and $\gamma(N+d-1)$, with all other coordinates equal to $\beta$, and
    that any two elements of $H$ are connected inside $H$ by a finite chain of unit
    moves at the terminal coordinate $N+d-1$. Assume also that $\beta$ is positive and
    $\beta,\gamma$-bounded. Let $u$, $x$, and $y$ be positive $\beta,\gamma$-bounded
    sequences. Suppose that $x$ and $y$ differ by a unit move at a coordinate $k$ with
    $N\le k$ and $k+1<N+d$, and that $y$ agrees with $x$ at every other coordinate below
    $N+d$. If the lifted representatives obtained by replacing coordinates below $N$ by
    $u$ have level-$N$ weighted partial sums differing by less than $1$, and if this
    displayed gap is at most the all-ones lower weighted tail
    $\operatorname{weighted\_tail}(d,w,\beta,1,N)$, then these lifted representatives are
    joined by a finite chain whose vertices are positive and $\beta,\gamma$-bounded and
    whose consecutive vertices have intersecting level-$N$ negative completion
    intervals. -/)
  (proof := /-- The positivity component of the explicit $\beta$ data makes every
    all-ones lower-tail summand non-negative, so the lower weighted tail at level $N$ is
    non-negative. The displayed comparison between the lifted level-$N$ partial-sum gap
    and this lower tail, together with
    \cref{lem:negative-icc-overlap-of-abs-sub-le}, gives a common point of the two
    lifted level-$N$ negative completion intervals. The positivity and
    $\beta,\gamma$-bounds of the lifted representatives follow coordinatewise from the
    corresponding hypotheses for $u$, $x$, and $y$. Applying
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-direct-overlap-chain-local}
    to this direct interval overlap gives the required finite positive bounded overlap
    chain. -/)
  (title := /-- Nonterminal small-gap lifted step frontier -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_lifted_representative_path_frontier_nonterminal_small_gap_step_chain_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hterminalBand : exists H : Set (Nat -> Nat),
      Set.Finite H /\
      (forall z : Nat -> Nat, H z ->
        positive_nat_seq z /\
        (forall n : Nat, beta n <= z n /\ z n <= gamma n) /\
        (forall n : Nat, n < N + d - 1 -> z n = beta n) /\
        (forall n : Nat, N + d <= n -> z n = beta n)) /\
      (exists x_low x_high : Nat -> Nat,
        H x_low /\ H x_high /\
        x_low (N + d - 1) = beta (N + d - 1) /\
        x_high (N + d - 1) = gamma (N + d - 1) /\
        (forall n : Nat, Not (n = N + d - 1) ->
          x_low n = beta n /\ x_high n = beta n)) /\
      forall x : Nat -> Nat, H x ->
        forall y : Nat -> Nat, H y ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = x /\
              chain r = y /\
              (forall m : Nat, m <= r -> H (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k + 1 = N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hbeta_data : positive_nat_seq beta /\
      (forall n : Nat, beta n <= beta n /\ beta n <= gamma n))
    (u x y : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hx_pos : positive_nat_seq x)
    (hy_pos : positive_nat_seq y)
    (hx_bounds : forall n : Nat, beta n <= x n /\ x n <= gamma n)
    (hy_bounds : forall n : Nat, beta n <= y n /\ y n <= gamma n)
    (k : Nat)
    (hNk : N <= k)
    (hk_nonterminal : k + 1 < N + d)
    (hunit : (x k + 1 = y k) \/ (y k + 1 = x k))
    (hfix : forall n : Nat, n < N + d -> Not (n = k) -> y n = x n)
    (hsmall :
      |(∑ n ∈ Finset.range (N + 1),
          (1 : Real) / weighted_window d w (fun n : Nat => if n < N then u n else x n) n) -
          (∑ n ∈ Finset.range (N + 1),
            (1 : Real) / weighted_window d w (fun n : Nat => if n < N then u n else y n) n)| <
        (1 : Real))
    (hgap_le_tail :
      |(∑ n ∈ Finset.range (N + 1),
          (1 : Real) / weighted_window d w (fun n : Nat => if n < N then u n else x n) n) -
          (∑ n ∈ Finset.range (N + 1),
            (1 : Real) / weighted_window d w (fun n : Nat => if n < N then u n else y n) n)| ≤
        weighted_tail d w beta (fun _ : Nat => 1) N) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = (fun n : Nat => if n < N then u n else x n) /\
        chain r = (fun n : Nat => if n < N then u n else y n) /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  classical
  let X : Nat -> Nat := fun n : Nat => if n < N then u n else x n
  let Y : Nat -> Nat := fun n : Nat => if n < N then u n else y n
  have hX_pos : positive_nat_seq X := by
    intro n
    by_cases hn : n < N
    · simpa [X, hn] using hu_pos n
    · simpa [X, hn] using hx_pos n
  have hY_pos : positive_nat_seq Y := by
    intro n
    by_cases hn : n < N
    · simpa [Y, hn] using hu_pos n
    · simpa [Y, hn] using hy_pos n
  have hX_bounds : forall n : Nat, beta n <= X n /\ X n <= gamma n := by
    intro n
    by_cases hn : n < N
    · simpa [X, hn] using hu_bounds n
    · simpa [X, hn] using hx_bounds n
  have hY_bounds : forall n : Nat, beta n <= Y n /\ Y n <= gamma n := by
    intro n
    by_cases hn : n < N
    · simpa [Y, hn] using hu_bounds n
    · simpa [Y, hn] using hy_bounds n
  have htail_nonneg : 0 <= weighted_tail d w beta (fun _ : Nat => 1) N := by
    rw [weighted_tail]
    have hwin_beta_pos : forall n : Nat, 0 < weighted_window d w beta n := by
      intro n
      unfold weighted_window
      refine Finset.prod_pos ?_
      intro j hj
      have hpos : 0 < (beta (n + j.val) : Real) := by
        exact_mod_cast hbeta_data.1 (n + j.val)
      exact pow_pos hpos (w j)
    exact tsum_nonneg (fun m : Nat => by
      exact div_nonneg (by norm_num) (le_of_lt (hwin_beta_pos (N + 1 + m))))
  have hoverlap : exists t : Real,
      (negative_completion_interval d w beta gamma N X) t /\
      (negative_completion_interval d w beta gamma N Y) t := by
    let SX : Real :=
      ∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w X n
    let SY : Real :=
      ∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w Y n
    let T : Real := weighted_tail d w beta (fun _ : Nat => 1) N
    have hgap : |SX - SY| <= T := by
      dsimp [SX, SY, T]
      simpa [X, Y] using hgap_le_tail
    have hinterval_overlap :=
      negative_icc_overlap_of_abs_sub_le (L1 := SX) (L2 := SY) (T := T)
        (by dsimp [T]; exact htail_nonneg) hgap
    simpa [negative_completion_interval, SX, SY, T] using hinterval_overlap
  simpa [X, Y] using
    (negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_direct_overlap_chain_local
      (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
      X Y hX_pos hY_pos hX_bounds hY_bounds hoverlap)

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-lifted-representative-path-frontier-gap-le-tail-local"
  (statement := /-- Fix $d$, $w$, $\beta$, $\gamma$, and $N$. Assume that $\beta$ is
    positive and satisfies $\beta(n)\le \gamma(n)$ for every $n$. Let $G$ be a set of
    sequences such that every $z\in G$ is positive, satisfies
    $\beta(n)\le z(n)\le \gamma(n)$ for every $n$, and agrees with $\beta$ for every
    $n<N$. Let $u$ be positive and $\beta,\gamma$-bounded, and let $x,y\in G$. Suppose
    that $x$ and $y$ make one permitted nonterminal unit move: there is a coordinate
    $k$ with $N\le k$ and $k+1<N+d$, the values at $k$ differ by one in either
    direction, and $y(n)=x(n)$ for every $n<N+d$ with $n\ne k$. If the level-$N$
    weighted partial sums of the lifted representatives $n\mapsto u(n)$ for $n<N$ and
    $x(n)$ otherwise, and $n\mapsto u(n)$ for $n<N$ and $y(n)$ otherwise, differ by at
    most the all-ones lower weighted tail
    $\operatorname{weighted\_tail}(d,w,\beta,1,N)$, then this same tail-control bound
    holds. -/)
  (proof := /-- The asserted comparison is exactly the supplied quantitative
    tail-control hypothesis for the displayed lifted nonterminal adjacent move. -/)
  (title := /-- Conditional lifted nonterminal adjacent gap below the lower tail -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_lifted_representative_path_frontier_gap_le_tail_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hbeta_data : positive_nat_seq beta /\
      (forall n : Nat, beta n <= beta n /\ beta n <= gamma n))
    (G : Set (Nat -> Nat))
    (hGmem : forall z : Nat -> Nat, G z ->
      positive_nat_seq z /\
      (forall n : Nat, beta n <= z n /\ z n <= gamma n) /\
      (forall n : Nat, n < N -> z n = beta n))
    (u x y : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hxG : G x)
    (hyG : G y)
    (hadj : exists k : Nat,
      N <= k /\
      k + 1 < N + d /\
      ((x k + 1 = y k) \/ (y k + 1 = x k)) /\
      forall n : Nat, n < N + d -> Not (n = k) -> y n = x n)
    (hgap_le_tail :
      |(∑ n ∈ Finset.range (N + 1),
          (1 : Real) / weighted_window d w (fun n : Nat => if n < N then u n else x n) n) -
          (∑ n ∈ Finset.range (N + 1),
            (1 : Real) / weighted_window d w (fun n : Nat => if n < N then u n else y n) n)| ≤
        weighted_tail d w beta (fun _ : Nat => 1) N) :
    |(∑ n ∈ Finset.range (N + 1),
        (1 : Real) / weighted_window d w (fun n : Nat => if n < N then u n else x n) n) -
        (∑ n ∈ Finset.range (N + 1),
          (1 : Real) / weighted_window d w (fun n : Nat => if n < N then u n else y n) n)| ≤
      weighted_tail d w beta (fun _ : Nat => 1) N := by
  exact hgap_le_tail

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-lifted-representative-path-frontier-adjacent-step-chain-local"
  (statement := /-- Fix natural numbers $d$ and $N$, weights
    $w:\operatorname{Fin}(d)\to\mathbb N$, and
    sequences $\beta,\gamma : \mathbb N\to\mathbb N$. Assume first that every two
    positive $\beta,\gamma$-bounded sequences which agree below $N$ either have
    intersecting level-$N$ negative completion intervals or have level-$N$ weighted
    partial sums, over the range $0,\ldots,N$, whose absolute difference is less than
    $1$. Assume second that every positive $\beta,\gamma$-bounded terminal-adjacent
    pair, meaning a unit move at some coordinate $k$ with $N\le k$ and $k+1=N+d$ and
    agreement at all other coordinates below $N+d$, is joined by a finite positive
    $\beta,\gamma$-bounded overlap chain. Assume also the terminal-band datum: a finite
    set $H$ of positive $\beta,\gamma$-bounded sequences, equal to $\beta$ below
    $N+d-1$ and from $N+d$ onward, containing low and high endpoint sequences at the
    terminal coordinate $N+d-1$, and internally connected by finite terminal unit-move
    chains. Finally assume that $\beta$ is positive and satisfies
    $\beta(n)\le\beta(n)\le\gamma(n)$ for every $n$.

    Let $G$ be a set whose members are positive, $\beta,\gamma$-bounded, and equal to
    $\beta$ below $N$. Let $u$ be positive and $\beta,\gamma$-bounded, and let
    $x,y\in G$. Suppose that $x$ and $y$ make one permitted unit move below $N+d$: for
    some $k$ with $N\le k<N+d$, their values at $k$ differ by one in either direction,
    and $y(n)=x(n)$ for every $n<N+d$ with $n\ne k$. Assume that whenever this displayed
    move is nonterminal, i.e. $k+1<N+d$, the absolute difference of the lifted
    level-$N$ weighted partial sums for the representatives obtained by using $u$ below
    $N$ and respectively $x$ or $y$ from $N$ onward is at most the all-ones lower
    weighted tail $\operatorname{weighted\_tail}(d,w,\beta,\mathbf 1,N)$. Then those two lifted
    representatives are joined by a finite chain from the first to the second, every
    vertex of the chain is positive and $\beta,\gamma$-bounded, and every consecutive
    pair in the chain has intersecting level-$N$ negative completion intervals. -/)
  (proof := /-- Lift $x$ and $y$ by replacing their coordinates below $N$ by $u$. If the
    move is terminal, apply
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-terminal-adjacent-chain-local}. If the move is nonterminal, apply
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-finite-gap-chain-or-small-gap-local}; the direct-overlap branch already gives the desired chain. In the small-gap branch, first use
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-lifted-representative-path-frontier-gap-le-tail-local}
    together with the assumed nonterminal tail-control input to compare the lifted
    partial-sum gap with the all-ones lower tail, and then apply
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-lifted-representative-path-frontier-nonterminal-small-gap-step-chain-local}. -/)
  (title := /-- Lifted adjacent-step chain -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_lifted_representative_path_frontier_adjacent_step_chain_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hfiniteGap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N -> u n = v n) ->
        (exists t : Real,
          (negative_completion_interval d w beta gamma N u) t /\
          (negative_completion_interval d w beta gamma N v) t) \/
        |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
            (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
          (1 : Real))
    (hterminalStep : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        N <= k /\
        k + 1 = N + d /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hterminalBand : exists H : Set (Nat -> Nat),
      Set.Finite H /\
      (forall z : Nat -> Nat, H z ->
        positive_nat_seq z /\
        (forall n : Nat, beta n <= z n /\ z n <= gamma n) /\
        (forall n : Nat, n < N + d - 1 -> z n = beta n) /\
        (forall n : Nat, N + d <= n -> z n = beta n)) /\
      (exists x_low x_high : Nat -> Nat,
        H x_low /\ H x_high /\
        x_low (N + d - 1) = beta (N + d - 1) /\
        x_high (N + d - 1) = gamma (N + d - 1) /\
        (forall n : Nat, Not (n = N + d - 1) ->
          x_low n = beta n /\ x_high n = beta n)) /\
      forall x : Nat -> Nat, H x ->
        forall y : Nat -> Nat, H y ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = x /\
              chain r = y /\
              (forall m : Nat, m <= r -> H (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k + 1 = N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hbeta_data : positive_nat_seq beta /\
      (forall n : Nat, beta n <= beta n /\ beta n <= gamma n))
    (G : Set (Nat -> Nat))
    (hGmem : forall z : Nat -> Nat, G z ->
      positive_nat_seq z /\
      (forall n : Nat, beta n <= z n /\ z n <= gamma n) /\
      (forall n : Nat, n < N -> z n = beta n))
    (u x y : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hxG : G x)
    (hyG : G y)
    (hadj : exists k : Nat,
      N <= k /\
      k < N + d /\
      ((x k + 1 = y k) \/ (y k + 1 = x k)) /\
      forall n : Nat, n < N + d -> Not (n = k) -> y n = x n)
    (hnonterminal_gap_le_tail :
      (exists k : Nat,
        N <= k /\
        k + 1 < N + d /\
        ((x k + 1 = y k) \/ (y k + 1 = x k)) /\
        forall n : Nat, n < N + d -> Not (n = k) -> y n = x n) ->
        |(∑ n ∈ Finset.range (N + 1),
            (1 : Real) / weighted_window d w (fun n : Nat => if n < N then u n else x n) n) -
            (∑ n ∈ Finset.range (N + 1),
              (1 : Real) / weighted_window d w (fun n : Nat => if n < N then u n else y n) n)| ≤
          weighted_tail d w beta (fun _ : Nat => 1) N) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = (fun n : Nat => if n < N then u n else x n) /\
        chain r = (fun n : Nat => if n < N then u n else y n) /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  classical
  let X : Nat -> Nat := fun n : Nat => if n < N then u n else x n
  let Y : Nat -> Nat := fun n : Nat => if n < N then u n else y n
  have hx_data := hGmem x hxG
  have hy_data := hGmem y hyG
  have hx_pos : positive_nat_seq x := hx_data.1
  have hy_pos : positive_nat_seq y := hy_data.1
  have hx_bounds : forall n : Nat, beta n <= x n /\ x n <= gamma n := hx_data.2.1
  have hy_bounds : forall n : Nat, beta n <= y n /\ y n <= gamma n := hy_data.2.1
  have hX_pos : positive_nat_seq X := by
    intro n
    by_cases hn : n < N
    · simpa [X, hn] using hu_pos n
    · simpa [X, hn] using hx_pos n
  have hY_pos : positive_nat_seq Y := by
    intro n
    by_cases hn : n < N
    · simpa [Y, hn] using hu_pos n
    · simpa [Y, hn] using hy_pos n
  have hX_bounds : forall n : Nat, beta n <= X n /\ X n <= gamma n := by
    intro n
    by_cases hn : n < N
    · simpa [X, hn] using hu_bounds n
    · simpa [X, hn] using hx_bounds n
  have hY_bounds : forall n : Nat, beta n <= Y n /\ Y n <= gamma n := by
    intro n
    by_cases hn : n < N
    · simpa [Y, hn] using hu_bounds n
    · simpa [Y, hn] using hy_bounds n
  have hXY_agree : forall n : Nat, n < N -> X n = Y n := by
    intro n hn
    simp [X, Y, hn]
  rcases hadj with ⟨k, hNk, hk_lt, hunit, hfix⟩
  have hk_cases : k + 1 = N + d ∨ k + 1 < N + d := by
    omega
  rcases hk_cases with hk_terminal | hk_nonterminal
  · have hterminal : exists k : Nat,
        N <= k /\
        k + 1 = N + d /\
        ((X k + 1 = Y k) \/ (Y k + 1 = X k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> X n = Y n) := by
      refine ⟨k, hNk, hk_terminal, ?_, ?_⟩
      · have hk_not_lt_N : ¬ k < N := by
          omega
        simpa [X, Y, hk_not_lt_N] using hunit
      · intro n hn hne
        by_cases hnN : n < N
        · simp [X, Y, hnN]
        · simpa [X, Y, hnN] using (hfix n hn hne).symm
    simpa [X, Y] using
      (negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_terminal_adjacent_chain_local
        (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
        hterminalStep X Y hX_pos hY_pos hX_bounds hY_bounds hterminal)
  · have hnonterminal : exists k : Nat,
        N <= k /\
        k + 1 < N + d /\
        ((x k + 1 = y k) \/ (y k + 1 = x k)) /\
        forall n : Nat, n < N + d -> Not (n = k) -> y n = x n := by
      exact ⟨k, hNk, hk_nonterminal, hunit, hfix⟩
    have hfg :=
      negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_finite_gap_chain_or_small_gap_local
        (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
        hfiniteGap X Y hX_pos hY_pos hX_bounds hY_bounds hXY_agree
    rcases hfg with hchain | hsmall
    · simpa [X, Y] using hchain
    · have htail :=
        negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_lifted_representative_path_frontier_gap_le_tail_local
          (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
          hbeta_data G hGmem u x y hu_pos hu_bounds hxG hyG hnonterminal
          (hnonterminal_gap_le_tail hnonterminal)
      exact
        negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_lifted_representative_path_frontier_nonterminal_small_gap_step_chain_local
          (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
          hterminalBand hbeta_data u x y hu_pos hu_bounds hx_pos hy_pos hx_bounds hy_bounds
          k hNk hk_nonterminal hunit hfix hsmall htail

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-lifted-representative-path-frontier-path-concat-local"
  (statement := /-- Fix $d$, $w$, $\beta$, $\gamma$, and $N$. Let
    $p_0,p_1,\ldots,p_r$ be a finite path of sequences and let $L$ be any lifting map on
    sequences. If every lifted vertex $L(p_m)$ is positive and $\beta,\gamma$-bounded,
    and if every adjacent lifted pair $L(p_m),L(p_{m+1})$ with $m<r$ is joined by a
    finite positive $\beta,\gamma$-bounded overlap chain, then $L(p_0)$ and $L(p_r)$
    are joined by such a chain. -/)
  (proof := /-- Induct on the length $r$. For $r=0$, use
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-lifted-representative-path-frontier-zero-chain-local}. For the successor step, apply the induction hypothesis to the initial segment and concatenate the resulting chain with the final adjacent-edge chain by
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-chain-trans-local}. -/)
  (title := /-- Concatenation along a lifted finite path -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_lifted_representative_path_frontier_path_concat_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    {r : Nat}
    (path : Nat -> Nat -> Nat)
    (lift : (Nat -> Nat) -> Nat -> Nat)
    (hlift_good : forall m : Nat, m <= r ->
      positive_nat_seq (lift (path m)) /\
      (forall n : Nat, beta n <= lift (path m) n /\ lift (path m) n <= gamma n))
    (hedge : forall m : Nat, m < r ->
      exists q : Nat,
        exists chain : Nat -> Nat -> Nat,
          chain 0 = lift (path m) /\
          chain q = lift (path (m + 1)) /\
          (forall j : Nat, j <= q ->
            positive_nat_seq (chain j) /\
            (forall n : Nat, beta n <= chain j n /\ chain j n <= gamma n)) /\
          forall j : Nat, j < q ->
            exists t : Real,
              (negative_completion_interval d w beta gamma N (chain j)) t /\
              (negative_completion_interval d w beta gamma N (chain (j + 1))) t) :
    exists q : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = lift (path 0) /\
        chain q = lift (path r) /\
        (forall j : Nat, j <= q ->
          positive_nat_seq (chain j) /\
          (forall n : Nat, beta n <= chain j n /\ chain j n <= gamma n)) /\
        forall j : Nat, j < q ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain j)) t /\
            (negative_completion_interval d w beta gamma N (chain (j + 1))) t := by
  induction r with
  | zero =>
      exact
        negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_lifted_representative_path_frontier_zero_chain_local
          (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
          (lift (path 0)) (hlift_good 0 le_rfl).1 (hlift_good 0 le_rfl).2
  | succ r ih =>
      have hleft : exists q : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = lift (path 0) /\
            chain q = lift (path r) /\
            (forall j : Nat, j <= q ->
              positive_nat_seq (chain j) /\
              (forall n : Nat, beta n <= chain j n /\ chain j n <= gamma n)) /\
            forall j : Nat, j < q ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain j)) t /\
                (negative_completion_interval d w beta gamma N (chain (j + 1))) t :=
        ih
          (fun m hm => hlift_good m (by omega))
          (fun m hm => hedge m (by omega))
      have hright : exists q : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = lift (path r) /\
            chain q = lift (path (Nat.succ r)) /\
            (forall j : Nat, j <= q ->
              positive_nat_seq (chain j) /\
              (forall n : Nat, beta n <= chain j n /\ chain j n <= gamma n)) /\
            forall j : Nat, j < q ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain j)) t /\
                (negative_completion_interval d w beta gamma N (chain (j + 1))) t := by
        simpa [Nat.succ_eq_add_one] using hedge r (Nat.lt_succ_self r)
      exact
        negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_chain_trans_local
          (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
          (u := lift (path 0)) (v := lift (path r)) (z := lift (path (Nat.succ r)))
          hleft hright

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-lifted-representative-path-frontier-local"
  (statement := /-- Fix $d\in\mathbb N$, $w:\operatorname{Fin}(d)\to\mathbb N$,
    $\beta,\gamma:\mathbb N\to\mathbb N$, and $N\in\mathbb N$. Assume that every pair
    of positive $\beta,\gamma$-bounded sequences agreeing below $N$ either has
    intersecting level-$N$ negative completion intervals or has level-$N$ weighted
    partial sums differing by less than $1$. Assume that every positive
    $\beta,\gamma$-bounded terminal-adjacent pair, with some coordinate $k$ satisfying
    $N\le k$ and $k+1=N+d$, unit difference at $k$, and agreement at every other
    coordinate below $N+d$, has a finite positive $\beta,\gamma$-bounded overlap
    chain.

    Assume that there is a finite terminal band $H$ whose members are positive,
    $\beta,\gamma$-bounded, equal to $\beta$ below $N+d-1$, and equal to $\beta$ from
    $N+d$ onward; that $H$ contains low and high endpoint sequences with terminal
    values respectively $\beta(N+d-1)$ and $\gamma(N+d-1)$ and with all other
    coordinates equal to $\beta$; and that any two members of $H$ are connected inside
    $H$ by finitely many terminal unit moves at a coordinate $k$ with $N\le k$ and
    $k+1=N+d$, all other coordinates below $N+d$ being fixed. Assume also that
    $\beta$ is positive and satisfies $\beta(n)\le\beta(n)\le\gamma(n)$ for every
    $n$.

    Let $G$ be a finite set of sequences. Assume every member of $G$ is positive,
    $\beta,\gamma$-bounded, and equal to $\beta$ below $N$, and assume that any two
    members of $G$ are connected inside $G$ by finitely many unit moves at coordinates
    $k$ with $N\le k<N+d$, all other coordinates below $N+d$ being fixed. Assume also
    the following edge-wise lifted tail control: for the fixed lower prefix used in the
    lift, every nonterminal adjacent edge in $G$, namely every edge whose changed
    coordinate satisfies $N\le k$ and $k+1<N+d$, has lifted level-$N$ weighted
    partial-sum gap at most
    $\operatorname{weighted\_tail}(d,w,\beta,\mathbf 1,N)$. Let
    $u,v,g_u,g_v:\mathbb N\to\mathbb N$. Suppose that $u$ and $v$ are positive and
    $\beta,\gamma$-bounded, agree below $N$, have level-$N$ weighted partial sums
    differing by less than $1$, and have disjoint level-$N$ negative completion
    intervals. Suppose $g_u,g_v\in G$ and, for every $n<N+d$, $g_u(n)$ equals
    $\beta(n)$ if $n<N$ and equals $u(n)$ otherwise, while $g_v(n)$ equals $\beta(n)$
    if $n<N$ and equals $v(n)$ otherwise. Then there is a finite chain from
    $n\mapsto u(n)$ for $n<N$ and $g_u(n)$ otherwise to $n\mapsto u(n)$ for $n<N$ and
    $g_v(n)$ otherwise, whose members are positive and $\beta,\gamma$-bounded and
    whose consecutive members have intersecting level-$N$ negative completion
    intervals. -/)
  (proof := /-- Choose a finite path in $G$ from $g_u$ to $g_v$, and lift each vertex by
    replacing its coordinates below $N$ with the common prefix of $u$. For each
    nonterminal edge of this path, the edge-wise lifted tail-control hypothesis gives
    exactly the additional gap estimate required by the adjacent-step lemma. Each
    adjacent lifted edge is then supplied by
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-lifted-representative-path-frontier-adjacent-step-chain-local}. The finitely many adjacent-edge chains are then concatenated along the lifted path by
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-lifted-representative-path-frontier-path-concat-local}, giving the asserted chain between the two lifted representatives. -/)
  (title := /-- Lifted representative path frontier -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_lifted_representative_path_frontier_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hfiniteGap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N -> u n = v n) ->
        (exists t : Real,
          (negative_completion_interval d w beta gamma N u) t /\
          (negative_completion_interval d w beta gamma N v) t) \/
        |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
            (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
          (1 : Real))
    (hterminalStep : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        N <= k /\
        k + 1 = N + d /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hterminalBand : exists H : Set (Nat -> Nat),
      Set.Finite H /\
      (forall x : Nat -> Nat, H x ->
        positive_nat_seq x /\
        (forall n : Nat, beta n <= x n /\ x n <= gamma n) /\
        (forall n : Nat, n < N + d - 1 -> x n = beta n) /\
        (forall n : Nat, N + d <= n -> x n = beta n)) /\
      (exists x_low x_high : Nat -> Nat,
        H x_low /\ H x_high /\
        x_low (N + d - 1) = beta (N + d - 1) /\
        x_high (N + d - 1) = gamma (N + d - 1) /\
        (forall n : Nat, Not (n = N + d - 1) ->
          x_low n = beta n /\ x_high n = beta n)) /\
      forall x : Nat -> Nat, H x ->
        forall y : Nat -> Nat, H y ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = x /\
              chain r = y /\
              (forall m : Nat, m <= r -> H (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k + 1 = N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hbeta_data : positive_nat_seq beta /\
      (forall n : Nat, beta n <= beta n /\ beta n <= gamma n))
    (G : Set (Nat -> Nat))
    (hGfinite : Set.Finite G)
    (hGmem : forall x : Nat -> Nat, G x ->
      positive_nat_seq x /\
      (forall n : Nat, beta n <= x n /\ x n <= gamma n) /\
      (forall n : Nat, n < N -> x n = beta n))
    (hGconn : forall x : Nat -> Nat, G x ->
      forall y : Nat -> Nat, G y ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = x /\
            chain r = y /\
            (forall m : Nat, m <= r -> G (chain m)) /\
            forall m : Nat, m < r ->
              exists k : Nat,
                N <= k /\
                k < N + d /\
                ((chain m k + 1 = chain (m + 1) k) \/
                  (chain (m + 1) k + 1 = chain m k)) /\
                forall n : Nat, n < N + d -> Not (n = k) ->
                  chain (m + 1) n = chain m n)
    (u v gu gv : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hagree : forall n : Nat, n < N -> u n = v n)
    (hgap :
      |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
          (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
        (1 : Real))
    (hnoOverlap : ¬ exists t : Real,
      (negative_completion_interval d w beta gamma N u) t /\
      (negative_completion_interval d w beta gamma N v) t)
    (hguG : G gu)
    (hgvG : G gv)
    (hgu_agree : forall n : Nat, n < N + d -> gu n = if n < N then beta n else u n)
    (hgv_agree : forall n : Nat, n < N + d -> gv n = if n < N then beta n else v n)
    (hGedge_tail : forall x y : Nat -> Nat,
      G x -> G y ->
      (exists k : Nat,
        N <= k /\
        k + 1 < N + d /\
        ((x k + 1 = y k) \/ (y k + 1 = x k)) /\
        forall n : Nat, n < N + d -> Not (n = k) -> y n = x n) ->
        |(∑ n ∈ Finset.range (N + 1),
            (1 : Real) / weighted_window d w (fun n : Nat => if n < N then u n else x n) n) -
            (∑ n ∈ Finset.range (N + 1),
              (1 : Real) / weighted_window d w (fun n : Nat => if n < N then u n else y n) n)| ≤
          weighted_tail d w beta (fun _ : Nat => 1) N) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = (fun n : Nat => if n < N then u n else gu n) /\
        chain r = (fun n : Nat => if n < N then u n else gv n) /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  classical
  let lift : (Nat -> Nat) -> Nat -> Nat := fun x n => if n < N then u n else x n
  rcases hGconn gu hguG gv hgvG with ⟨r, path, hpath_zero, hpath_last, hpath_mem, hpath_adj⟩
  have hlift_good : forall m : Nat, m <= r ->
      positive_nat_seq (lift (path m)) /\
      (forall n : Nat, beta n <= lift (path m) n /\ lift (path m) n <= gamma n) := by
    intro m hm
    have hmem : G (path m) := hpath_mem m hm
    have hdata := hGmem (path m) hmem
    refine ⟨?_, ?_⟩
    · intro n
      by_cases hn : n < N
      · simpa [lift, hn] using hu_pos n
      · simpa [lift, hn] using hdata.1 n
    · intro n
      by_cases hn : n < N
      · simpa [lift, hn] using hu_bounds n
      · simpa [lift, hn] using hdata.2.1 n
  have hedge : forall m : Nat, m < r ->
      exists q : Nat,
        exists chain : Nat -> Nat -> Nat,
          chain 0 = lift (path m) /\
          chain q = lift (path (m + 1)) /\
          (forall j : Nat, j <= q ->
            positive_nat_seq (chain j) /\
            (forall n : Nat, beta n <= chain j n /\ chain j n <= gamma n)) /\
          forall j : Nat, j < q ->
            exists t : Real,
              (negative_completion_interval d w beta gamma N (chain j)) t /\
              (negative_completion_interval d w beta gamma N (chain (j + 1))) t := by
    intro m hm
    have hxG : G (path m) := hpath_mem m (by omega)
    have hyG : G (path (m + 1)) := hpath_mem (m + 1) (by omega)
    have hadj := hpath_adj m hm
    simpa [lift] using
      (negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_lifted_representative_path_frontier_adjacent_step_chain_local
        (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
        hfiniteGap hterminalStep hterminalBand hbeta_data G hGmem u
        (path m) (path (m + 1)) hu_pos hu_bounds hxG hyG hadj
        (by
          intro hnonterminal
          exact hGedge_tail (path m) (path (m + 1)) hxG hyG hnonterminal))
  have hconcat :=
    negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_lifted_representative_path_frontier_path_concat_local
      (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N) (r := r)
      path lift hlift_good hedge
  simpa [lift, hpath_zero, hpath_last] using hconcat

@[blueprint "def:representative-edge-tail-property"
  (statement := /-- Fix $d$, $w$, $\beta$, $\gamma$, and $N$, let $G$ be a
    representative band, and let $u:\mathbb N\to\mathbb N$ be the lower prefix used to
    lift representatives. The predicate
    $\operatorname{representative\_edge\_tail\_property}(d,w,\beta,\gamma,N,G,u)$ says
    that every nonterminal unit edge $x,y\in G$ has lifted level-$N$ weighted
    partial-sum gap, with prefix $u$ below $N$, at most the all-ones lower weighted
    tail $\operatorname{weighted\_tail}(d,w,\beta,\mathbf 1,N)$. -/)
  (title := /-- Representative edge-tail property -/)
  (latexEnv := "definition")]
def representative_edge_tail_property
    (d : Nat) (w : Fin d -> Nat) (beta gamma : Nat -> Nat) (N : Nat)
    (G : Set (Nat -> Nat)) (u : Nat -> Nat) : Prop :=
  forall x y : Nat -> Nat,
    G x -> G y ->
    (exists k : Nat,
      N <= k /\
      k + 1 < N + d /\
      ((x k + 1 = y k) \/ (y k + 1 = x k)) /\
      forall n : Nat, n < N + d -> Not (n = k) -> y n = x n) ->
      |(∑ n ∈ Finset.range (N + 1),
          (1 : Real) / weighted_window d w (fun n : Nat => if n < N then u n else x n) n) -
          (∑ n ∈ Finset.range (N + 1),
            (1 : Real) / weighted_window d w (fun n : Nat => if n < N then u n else y n) n)| <=
        weighted_tail d w beta (fun _ : Nat => 1) N

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-representatives-frontier-edge-tail-control-local"
  (statement := /-- Fix $d$, $w$, $\beta$, $\gamma$, and $N$. Assume the fixed-level
    finite-gap alternative, the terminal-adjacent bridge, the finite terminal band, the
    positivity and boundedness data for $\beta$, and a finite representative band $G$
    whose members are positive, $\beta,\gamma$-bounded, equal to $\beta$ below $N$, and
    connected by unit moves at coordinates $N\le k<N+d$, and assume that this band
    carries the quantitative edge-tail invariant
    \cref{def:representative-edge-tail-property} for the lower prefix $u$. Let
    $u,v,g_u,g_v:\mathbb N\to\mathbb N$ be positive $\beta,\gamma$-bounded endpoints
    agreeing below $N$, with level-$N$ weighted partial sums differing by less than
    $1$, with disjoint level-$N$ negative completion intervals, and with
    representatives $g_u,g_v\in G$ agreeing below $N+d$ with the corresponding
    sequences obtained by replacing the prefix below $N$ by $\beta$. Then every
    nonterminal adjacent edge $x,y\in G$ has lifted level-$N$ weighted partial-sum gap,
    with the common lower prefix of $u$, at most
    $\operatorname{weighted\_tail}(d,w,\beta,\mathbf 1,N)$. -/)
  (proof := /-- The conclusion is precisely the quantitative edge-tail invariant
    \cref{def:representative-edge-tail-property} assumed for the representative band
    $G$ and lower prefix $u$. Therefore the asserted property follows directly from
    that hypothesis. -/)
  (title := /-- Edge-wise tail control for lifted representative frontiers -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_representatives_frontier_edge_tail_control_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hfiniteGap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N -> u n = v n) ->
        (exists t : Real,
          (negative_completion_interval d w beta gamma N u) t /\
          (negative_completion_interval d w beta gamma N v) t) \/
        |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
            (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
          (1 : Real))
    (hterminalStep : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        N <= k /\
        k + 1 = N + d /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hterminalBand : exists H : Set (Nat -> Nat),
      Set.Finite H /\
      (forall x : Nat -> Nat, H x ->
        positive_nat_seq x /\
        (forall n : Nat, beta n <= x n /\ x n <= gamma n) /\
        (forall n : Nat, n < N + d - 1 -> x n = beta n) /\
        (forall n : Nat, N + d <= n -> x n = beta n)) /\
      (exists x_low x_high : Nat -> Nat,
        H x_low /\ H x_high /\
        x_low (N + d - 1) = beta (N + d - 1) /\
        x_high (N + d - 1) = gamma (N + d - 1) /\
        (forall n : Nat, Not (n = N + d - 1) ->
          x_low n = beta n /\ x_high n = beta n)) /\
      forall x : Nat -> Nat, H x ->
        forall y : Nat -> Nat, H y ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = x /\
              chain r = y /\
              (forall m : Nat, m <= r -> H (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k + 1 = N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hbeta_data : positive_nat_seq beta /\
      (forall n : Nat, beta n <= beta n /\ beta n <= gamma n))
    (G : Set (Nat -> Nat))
    (hGfinite : Set.Finite G)
    (hGmem : forall x : Nat -> Nat, G x ->
      positive_nat_seq x /\
      (forall n : Nat, beta n <= x n /\ x n <= gamma n) /\
      (forall n : Nat, n < N -> x n = beta n))
    (hGconn : forall x : Nat -> Nat, G x ->
      forall y : Nat -> Nat, G y ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = x /\
            chain r = y /\
            (forall m : Nat, m <= r -> G (chain m)) /\
            forall m : Nat, m < r ->
              exists k : Nat,
                N <= k /\
                k < N + d /\
                ((chain m k + 1 = chain (m + 1) k) \/
                  (chain (m + 1) k + 1 = chain m k)) /\
                forall n : Nat, n < N + d -> Not (n = k) ->
                  chain (m + 1) n = chain m n)
    (u v gu gv : Nat -> Nat)
    (hGedgeTail : representative_edge_tail_property d w beta gamma N G u)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hagree : forall n : Nat, n < N -> u n = v n)
    (hgap :
      |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
          (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
        (1 : Real))
    (hnoOverlap : ¬ exists t : Real,
      (negative_completion_interval d w beta gamma N u) t /\
      (negative_completion_interval d w beta gamma N v) t)
    (hguG : G gu)
    (hgvG : G gv)
    (hgu_agree : forall n : Nat, n < N + d -> gu n = if n < N then beta n else u n)
    (hgv_agree : forall n : Nat, n < N + d -> gv n = if n < N then beta n else v n) :
    representative_edge_tail_property d w beta gamma N G u := by
  exact hGedgeTail

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-representatives-frontier-local"
  (statement := /-- Fix $d\in\mathbb N$, $w:\operatorname{Fin}(d)\to\mathbb N$,
    $\beta,\gamma:\mathbb N\to\mathbb N$, and $N\in\mathbb N$. Assume that every pair
    of positive $\beta,\gamma$-bounded sequences agreeing below $N$ either has
    intersecting level-$N$ negative completion intervals or has level-$N$ weighted
    partial sums differing by less than $1$. Assume that every pair of positive
    $\beta,\gamma$-bounded sequences agreeing below $N+d$ admits a finite chain from
    the first sequence to the second whose members are positive and
    $\beta,\gamma$-bounded and whose consecutive members have intersecting level-$N$
    negative completion intervals. Assume also that the same finite overlap-chain
    conclusion holds for every positive $\beta,\gamma$-bounded terminal-adjacent pair:
    there is a coordinate $k$ with $N\le k$ and $k+1=N+d$, the two values at $k$ differ
    by one in either direction, and all other coordinates below $N+d$ agree.

    Assume that there is a finite terminal band $H$ such that every member of $H$ is
    positive, $\beta,\gamma$-bounded, equal to $\beta$ below $N+d-1$, and equal to
    $\beta$ from $N+d$ onward; $H$ contains low and high endpoint sequences whose
    values at $N+d-1$ are respectively $\beta(N+d-1)$ and $\gamma(N+d-1)$ and which
    equal $\beta$ at every other coordinate; and any two members of $H$ are connected
    inside $H$ by finitely many unit moves at a coordinate $k$ with $N\le k$ and
    $k+1=N+d$, all other coordinates below $N+d$ being fixed. Assume explicitly that
    $\beta$ is positive and that $\beta(n)\le\beta(n)\le\gamma(n)$ for every $n$.

    Let $G$ be a finite set of sequences. Assume every member of $G$ is positive,
    $\beta,\gamma$-bounded, and equal to $\beta$ below $N$, and that any two members of
    $G$ are connected inside $G$ by finitely many single-coordinate unit moves at
    coordinates $k$ with $N\le k<N+d$, with all other coordinates below $N+d$ fixed.
    Let $u,v,g_u,g_v:\mathbb N\to\mathbb N$. Suppose that the representative band $G$
    satisfies the edge-tail invariant
    \cref{def:representative-edge-tail-property} for the lower prefix $u$. Suppose that $u$ and $v$ are positive and
    $\beta,\gamma$-bounded, agree below $N$, have level-$N$ weighted partial sums
    differing by less than $1$, and have disjoint level-$N$ negative completion
    intervals. Suppose that $g_u,g_v\in G$ and, for every $n<N+d$, $g_u(n)$ equals
    $\beta(n)$ if $n<N$ and equals $u(n)$ otherwise, while $g_v(n)$ equals $\beta(n)$
    if $n<N$ and equals $v(n)$ otherwise. Then there is a finite chain from $u$ to
    $v$ whose members are positive and $\beta,\gamma$-bounded and whose consecutive
    members have intersecting level-$N$ negative completion intervals. -/)
  (proof := /-- Let $\tilde g_u$ and $\tilde g_v$ be obtained from $g_u$ and $g_v$ by
    replacing their coordinates below $N$ by the common prefix of $u$. The representative
    identities imply that $u$ agrees with $\tilde g_u$ below $N+d$ and that
    $\tilde g_v$ agrees with $v$ below $N+d$; therefore
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-same-prefix-chain-local}
    gives finite positive bounded overlap chains for the two endpoint attachments. The
    edge-tail-control input required for the lifted representative path is extracted
    from the assumed representative-band invariant by
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-representatives-frontier-edge-tail-control-local}.
    With this input, the lifted representative path is exactly
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-lifted-representative-path-frontier-local}. Concatenating the three chains with
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-chain-trans-local}
    gives the asserted chain from $u$ to $v$. -/)
  (title := /-- Representative finite-band assembly frontier -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_representatives_frontier_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hfiniteGap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N -> u n = v n) ->
        (exists t : Real,
          (negative_completion_interval d w beta gamma N u) t /\
          (negative_completion_interval d w beta gamma N v) t) \/
        |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
            (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
          (1 : Real))
    (hsamePrefixBridge : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N + d -> u n = v n) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hterminalStep : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        N <= k /\
        k + 1 = N + d /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hterminalBand : exists H : Set (Nat -> Nat),
      Set.Finite H /\
      (forall x : Nat -> Nat, H x ->
        positive_nat_seq x /\
        (forall n : Nat, beta n <= x n /\ x n <= gamma n) /\
        (forall n : Nat, n < N + d - 1 -> x n = beta n) /\
        (forall n : Nat, N + d <= n -> x n = beta n)) /\
      (exists x_low x_high : Nat -> Nat,
        H x_low /\ H x_high /\
        x_low (N + d - 1) = beta (N + d - 1) /\
        x_high (N + d - 1) = gamma (N + d - 1) /\
        (forall n : Nat, Not (n = N + d - 1) ->
          x_low n = beta n /\ x_high n = beta n)) /\
      forall x : Nat -> Nat, H x ->
        forall y : Nat -> Nat, H y ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = x /\
              chain r = y /\
              (forall m : Nat, m <= r -> H (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k + 1 = N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hbeta_data : positive_nat_seq beta /\
      (forall n : Nat, beta n <= beta n /\ beta n <= gamma n))
    (G : Set (Nat -> Nat))
    (hGfinite : Set.Finite G)
    (hGmem : forall x : Nat -> Nat, G x ->
      positive_nat_seq x /\
      (forall n : Nat, beta n <= x n /\ x n <= gamma n) /\
      (forall n : Nat, n < N -> x n = beta n))
    (hGconn : forall x : Nat -> Nat, G x ->
      forall y : Nat -> Nat, G y ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = x /\
            chain r = y /\
            (forall m : Nat, m <= r -> G (chain m)) /\
            forall m : Nat, m < r ->
              exists k : Nat,
                N <= k /\
                k < N + d /\
                ((chain m k + 1 = chain (m + 1) k) \/
                  (chain (m + 1) k + 1 = chain m k)) /\
                forall n : Nat, n < N + d -> Not (n = k) ->
                  chain (m + 1) n = chain m n)
    (u v gu gv : Nat -> Nat)
    (hGedgeTail : representative_edge_tail_property d w beta gamma N G u)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hagree : forall n : Nat, n < N -> u n = v n)
    (hgap :
      |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
          (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
        (1 : Real))
    (hnoOverlap : ¬ exists t : Real,
      (negative_completion_interval d w beta gamma N u) t /\
      (negative_completion_interval d w beta gamma N v) t)
    (hguG : G gu)
    (hgvG : G gv)
    (hgu_agree : forall n : Nat, n < N + d -> gu n = if n < N then beta n else u n)
    (hgv_agree : forall n : Nat, n < N + d -> gv n = if n < N then beta n else v n) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  let guLift : Nat -> Nat := fun n : Nat => if n < N then u n else gu n
  let gvLift : Nat -> Nat := fun n : Nat => if n < N then u n else gv n
  have hgu_data := hGmem gu hguG
  have hgv_data := hGmem gv hgvG
  have hguLift_pos : positive_nat_seq guLift := by
    intro n
    by_cases hn : n < N
    · simpa [guLift, hn] using hu_pos n
    · simpa [guLift, hn] using hgu_data.1 n
  have hguLift_bounds : forall n : Nat, beta n <= guLift n /\ guLift n <= gamma n := by
    intro n
    by_cases hn : n < N
    · simpa [guLift, hn] using hu_bounds n
    · simpa [guLift, hn] using hgu_data.2.1 n
  have hgvLift_pos : positive_nat_seq gvLift := by
    intro n
    by_cases hn : n < N
    · simpa [gvLift, hn] using hu_pos n
    · simpa [gvLift, hn] using hgv_data.1 n
  have hgvLift_bounds : forall n : Nat, beta n <= gvLift n /\ gvLift n <= gamma n := by
    intro n
    by_cases hn : n < N
    · simpa [gvLift, hn] using hu_bounds n
    · simpa [gvLift, hn] using hgv_data.2.1 n
  have hprefix_left : forall n : Nat, n < N + d -> u n = guLift n := by
    intro n hn
    by_cases hnN : n < N
    · simp [guLift, hnN]
    · have hgu_eq : gu n = u n := by
        simpa [hnN] using hgu_agree n hn
      simpa [guLift, hnN] using hgu_eq.symm
  have hprefix_right : forall n : Nat, n < N + d -> gvLift n = v n := by
    intro n hn
    by_cases hnN : n < N
    · simpa [gvLift, hnN] using hagree n hnN
    · have hgv_eq : gv n = v n := by
        simpa [hnN] using hgv_agree n hn
      simpa [gvLift, hnN] using hgv_eq
  have hleft :=
    negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_same_prefix_chain_local
      (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
      (hsamePrefixBridge := hsamePrefixBridge) (u := u) (v := guLift)
      (hu_pos := hu_pos) (hv_pos := hguLift_pos)
      (hu_bounds := hu_bounds) (hv_bounds := hguLift_bounds)
      (hprefix := hprefix_left)
  have hright :=
    negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_same_prefix_chain_local
      (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
      (hsamePrefixBridge := hsamePrefixBridge) (u := gvLift) (v := v)
      (hu_pos := hgvLift_pos) (hv_pos := hv_pos)
      (hu_bounds := hgvLift_bounds) (hv_bounds := hv_bounds)
      (hprefix := hprefix_right)
  have hedgeTail : representative_edge_tail_property d w beta gamma N G u :=
    negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_representatives_frontier_edge_tail_control_local
      (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
      (hfiniteGap := hfiniteGap) (hterminalStep := hterminalStep)
      (hterminalBand := hterminalBand) (hbeta_data := hbeta_data)
      (G := G) (hGfinite := hGfinite) (hGmem := hGmem) (hGconn := hGconn)
      (u := u) (v := v) (gu := gu) (gv := gv) (hGedgeTail := hGedgeTail)
      (hu_pos := hu_pos) (hv_pos := hv_pos) (hu_bounds := hu_bounds)
      (hv_bounds := hv_bounds) (hagree := hagree) (hgap := hgap)
      (hnoOverlap := hnoOverlap) (hguG := hguG) (hgvG := hgvG)
      (hgu_agree := hgu_agree) (hgv_agree := hgv_agree)
  have hmiddle :
      exists r : Nat,
        exists chain : Nat -> Nat -> Nat,
          chain 0 = guLift /\
          chain r = gvLift /\
          (forall m : Nat, m <= r ->
            positive_nat_seq (chain m) /\
            (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
          forall m : Nat, m < r ->
            exists t : Real,
              (negative_completion_interval d w beta gamma N (chain m)) t /\
              (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
    simpa [guLift, gvLift] using
      (negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_lifted_representative_path_frontier_local
        (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
        (hfiniteGap := hfiniteGap) (hterminalStep := hterminalStep)
        (hterminalBand := hterminalBand) (hbeta_data := hbeta_data)
        (G := G) (hGfinite := hGfinite) (hGmem := hGmem) (hGconn := hGconn)
        (u := u) (v := v) (gu := gu) (gv := gv)
        (hu_pos := hu_pos) (hv_pos := hv_pos)
        (hu_bounds := hu_bounds) (hv_bounds := hv_bounds)
        (hagree := hagree) (hgap := hgap) (hnoOverlap := hnoOverlap)
        (hguG := hguG) (hgvG := hgvG)
        (hgu_agree := hgu_agree) (hgv_agree := hgv_agree)
        (hGedge_tail := hedgeTail))
  have hleft_middle :=
    negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_chain_trans_local
      (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
      (u := u) (v := guLift) (z := gvLift) hleft hmiddle
  exact
    negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_chain_trans_local
      (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
      (u := u) (v := gvLift) (z := v) hleft_middle hright

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-local"
  (statement := /-- Fix $d\in\mathbb N$, $w : \operatorname{Fin}(d)\to\mathbb N$,
    $\beta,\gamma : \mathbb N\to\mathbb N$, and $N\in\mathbb N$. Assume first that every
    positive $\beta,\gamma$-bounded pair agreeing below $N$ either has intersecting
    level-$N$ negative completion intervals or has level-$N$ weighted partial sums
    $\sum_{n<N+1}1/\operatorname{weighted\_window}_{d,w}(u,n)$ and
    $\sum_{n<N+1}1/\operatorname{weighted\_window}_{d,w}(v,n)$ differing by less than
    $1$. Assume that every positive $\beta,\gamma$-bounded pair agreeing below $N+d$
    has a finite positive $\beta,\gamma$-bounded overlap chain, and assume the same for
    every positive $\beta,\gamma$-bounded terminal-adjacent pair with a coordinate $k$
    satisfying $N\le k$, $k+1=N+d$, unit adjacency at $k$, and agreement at every other
    coordinate below $N+d$.

    Assume that there is a finite set $G$ of positive $\beta,\gamma$-bounded sequences
    equal to $\beta$ below $N$, such that every positive $\beta,\gamma$-bounded sequence
    equal to $\beta$ below $N$ is represented by some member of $G$ agreeing with it
    below $N+d$, and any two members of $G$ are connected inside $G$ by finitely many
    single-coordinate unit moves at coordinates $k$ with $N\le k<N+d$, with all other
    coordinates below $N+d$ unchanged. Assume also that there is a finite set $G$ of
    positive $\beta,\gamma$-bounded sequences equal to $\beta$ below $N+d-1$ and from
    $N+d$ onward, containing low and high endpoint sequences whose values at $N+d-1$
    are respectively $\beta(N+d-1)$ and $\gamma(N+d-1)$ and which equal $\beta$ at all
    other coordinates, and such that any two members of this $G$ are connected inside
    $G$ by finitely many single-coordinate unit moves at the coordinate $k$ satisfying
    $N\le k$ and $k+1=N+d$, with all other coordinates below $N+d$ unchanged.

    Then every positive $\beta,\gamma$-bounded pair $u,v$ agreeing below $N$, whose
    level-$N$ weighted partial sums differ by less than $1$ and whose level-$N$ negative
    completion intervals do not intersect, admits a finite chain from $u$ to $v$ whose
    every member is positive and $\beta,\gamma$-bounded and whose consecutive members
    have intersecting level-$N$ negative completion intervals. -/)
  (proof := /-- First apply
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-beta-bounds-local}
    to the terminal band to extract positivity of $\beta$ and the inequalities
    $\beta(n)\le\gamma(n)$ for all $n$. Use the prefix-band covering property to choose
    representatives $g_u,g_v$ for the sequences obtained from $u$ and $v$ by replacing
    their common prefix below $N$ by $\beta$. The remaining representative-band
    assembly is exactly
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-representatives-frontier-local}. -/)
  (title := /-- Finite-band assembly frontier for the no-direct-overlap core -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hfiniteGap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N -> u n = v n) ->
        (exists t : Real,
          (negative_completion_interval d w beta gamma N u) t /\
          (negative_completion_interval d w beta gamma N v) t) \/
        |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
            (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
          (1 : Real))
    (hsamePrefixBridge : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N + d -> u n = v n) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hterminalStep : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        N <= k /\
        k + 1 = N + d /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hadmBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N -> u n = beta n)) /\
      (forall a : Nat -> Nat,
        positive_nat_seq a ->
        (forall n : Nat, beta n <= a n /\ a n <= gamma n) ->
        (forall n : Nat, n < N -> a n = beta n) ->
          exists u : Nat -> Nat,
            G u /\ (forall n : Nat, n < N + d -> u n = a n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k < N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hterminalBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N + d - 1 -> u n = beta n) /\
        (forall n : Nat, N + d <= n -> u n = beta n)) /\
      (exists u_low u_high : Nat -> Nat,
        G u_low /\ G u_high /\
        u_low (N + d - 1) = beta (N + d - 1) /\
        u_high (N + d - 1) = gamma (N + d - 1) /\
        (forall n : Nat, Not (n = N + d - 1) ->
          u_low n = beta n /\ u_high n = beta n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k + 1 = N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (u v : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hagree : forall n : Nat, n < N -> u n = v n)
    (hgap :
      |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
          (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
        (1 : Real))
    (hnoOverlap : ¬ exists t : Real,
      (negative_completion_interval d w beta gamma N u) t /\
      (negative_completion_interval d w beta gamma N v) t) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  sorry_using [negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_beta_bounds_local,
    negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_representatives_frontier_local]

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core"
  (statement := /-- Fix $d$, $w : \operatorname{Fin}(d)\to\mathbb N$,
    $\beta,\gamma : \mathbb N\to\mathbb N$, and $N$, and assume that $\beta,\gamma$
    are interval-admissible. Assume first that every positive $\beta,\gamma$-bounded
    pair agreeing below $N$ either has intersecting level-$N$ negative completion
    intervals or has level-$N$ weighted partial sums
    $\sum_{n<N+1}1/\operatorname{weighted\_window}_{d,w}(u,n)$ and
    $\sum_{n<N+1}1/\operatorname{weighted\_window}_{d,w}(v,n)$ differing by less
    than $1$. Assume that every positive $\beta,\gamma$-bounded terminal-adjacent pair,
    with adjacency at some $k$ satisfying $N\le k$ and $k+1=N+d$ and with agreement at
    all other coordinates below $N+d$, has a positive $\beta,\gamma$-bounded overlap
    chain. Assume that there is a finite prefix band of positive $\beta,\gamma$-bounded
    sequences equal to $\beta$ below $N$, representing every positive
    $\beta,\gamma$-bounded sequence equal to $\beta$ below $N$ on all coordinates below
    $N+d$, and connected inside the band by single-coordinate unit moves at coordinates
    $k$ with $N\le k<N+d$. Assume that there is a finite terminal band of positive
    $\beta,\gamma$-bounded sequences equal to $\beta$ below $N+d-1$ and from $N+d$
    onward, containing low and high endpoint sequences whose only possible non-$\beta$
    coordinate is $N+d-1$, where their values are respectively $\beta(N+d-1)$ and
    $\gamma(N+d-1)$, and connected inside the band by single-coordinate unit moves at
    coordinates $k$ satisfying $N\le k$ and $k+1=N+d$. Assume also that every positive
    $\beta,\gamma$-bounded pair with intersecting level-$N$ negative completion
    intervals has a positive $\beta,\gamma$-bounded overlap chain. Then, for every
    positive $\beta,\gamma$-bounded pair $u,v$ agreeing below $N$, if their level-$N$
    weighted partial sums differ by less than $1$ and their level-$N$ negative
    completion intervals do not intersect, there exists a finite chain from $u$ to $v$
    whose every member is positive and $\beta,\gamma$-bounded and whose consecutive
    members have intersecting level-$N$ negative completion intervals. -/)
  (proof := /-- Apply the finite-band assembly frontier
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-finite-band-assembly-frontier-local}.
    Its same-prefix bridge input is supplied by
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-same-prefix-bridge-local},
    and its terminal-adjacent bridge input is supplied by
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core-terminal-bridge-local}.
    The remaining hypotheses are exactly the finite-gap dichotomy, the two band data,
    the positivity and boundedness assumptions on $u,v$, their agreement below $N$, the
    small-gap inequality, and the negation of direct interval intersection. -/)
  (title := /-- No-direct-overlap core of the local small-gap frontier -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hadm : interval_admissible beta gamma)
    (hfiniteGap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N -> u n = v n) ->
        (exists t : Real,
          (negative_completion_interval d w beta gamma N u) t /\
          (negative_completion_interval d w beta gamma N v) t) \/
        |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
            (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
          (1 : Real))
    (hterminalBridge : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        N <= k /\
        k + 1 = N + d /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hadmBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N -> u n = beta n)) /\
      (forall a : Nat -> Nat,
        positive_nat_seq a ->
        (forall n : Nat, beta n <= a n /\ a n <= gamma n) ->
        (forall n : Nat, n < N -> a n = beta n) ->
          exists u : Nat -> Nat,
            G u /\ (forall n : Nat, n < N + d -> u n = a n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k < N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hterminalBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N + d - 1 -> u n = beta n) /\
        (forall n : Nat, N + d <= n -> u n = beta n)) /\
      (exists u_low u_high : Nat -> Nat,
        G u_low /\ G u_high /\
        u_low (N + d - 1) = beta (N + d - 1) /\
        u_high (N + d - 1) = gamma (N + d - 1) /\
        (forall n : Nat, Not (n = N + d - 1) ->
          u_low n = beta n /\ u_high n = beta n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k + 1 = N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hsingleOverlap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists t : Real,
        (negative_completion_interval d w beta gamma N u) t /\
        (negative_completion_interval d w beta gamma N v) t) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (u v : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hagree : forall n : Nat, n < N -> u n = v n)
    (hgap :
      |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
          (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
        (1 : Real))
    (hnoOverlap : ¬ exists t : Real,
      (negative_completion_interval d w beta gamma N u) t /\
      (negative_completion_interval d w beta gamma N v) t) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  exact negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_finite_band_assembly_frontier_local
    (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
    hfiniteGap
    (negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_same_prefix_bridge_local
      (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
      hadm hsingleOverlap)
    (negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core_terminal_bridge_local
      (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
      hterminalBridge)
    hadmBand hterminalBand u v hu_pos hv_pos hu_bounds hv_bounds hagree hgap hnoOverlap

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier"
  (statement := /-- Fix $d$, $w : \operatorname{Fin}(d)\to\mathbb N$,
    $\beta,\gamma : \mathbb N\to\mathbb N$, and $N$, and assume that $\beta,\gamma$
    are interval-admissible. A positive $\beta,\gamma$-bounded overlap chain from $x$
    to $y$ is a finite chain $c_0,\ldots,c_r$ with $c_0=x$, $c_r=y$, every $c_m$
    positive and $\beta,\gamma$-bounded, and consecutive level-$N$ negative completion
    intervals intersecting. Assume that every positive $\beta,\gamma$-bounded pair
    agreeing below $N$ either has intersecting level-$N$ negative completion intervals
    or has level-$N$ weighted partial sums differing by less than $1$. Assume that every
    positive $\beta,\gamma$-bounded terminal-adjacent pair, with adjacency at a
    coordinate $k$ satisfying $N\le k$ and $k+1=N+d$ and agreement at all other
    coordinates below $N+d$, has a positive $\beta,\gamma$-bounded overlap chain.
    Assume that there is a finite prefix band of positive $\beta,\gamma$-bounded
    sequences equal to $\beta$ below $N$, representing every such sequence on all
    coordinates below $N+d$, and connected inside the band by single-coordinate unit
    moves at coordinates $k$ with $N\le k<N+d$. Assume that there is a finite terminal
    band of positive $\beta,\gamma$-bounded sequences equal to $\beta$ below $N+d-1$
    and from $N+d$ onward, containing the low and high endpoint sequences at coordinate
    $N+d-1$, and connected inside the band by single-coordinate unit moves at
    coordinates $k$ satisfying $N\le k$ and $k+1=N+d$.
    Finally, assume that every positive $\beta,\gamma$-bounded pair with intersecting
    level-$N$ negative completion intervals has a positive $\beta,\gamma$-bounded
    overlap chain. Then every positive $\beta,\gamma$-bounded pair $u,v$ agreeing below
    $N$ whose level-$N$ weighted partial sums differ by less than $1$ has a positive
    $\beta,\gamma$-bounded overlap chain from $u$ to $v$. -/)
  (proof := /-- Split according to whether the two level-$N$ negative completion
    intervals directly intersect. In the overlap branch,
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-overlap-step}
    converts the direct intersection into the required finite positive bounded overlap
    chain. In the complementary branch, apply the local frontier
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier-no-direct-overlap-core},
    whose hypotheses are precisely the displayed fixed-level hypotheses together with
    the negation of direct intersection. -/)
  (title := /-- Small-gap branch frontier at a fixed level -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hadm : interval_admissible beta gamma)
    (hfiniteGap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N -> u n = v n) ->
        (exists t : Real,
          (negative_completion_interval d w beta gamma N u) t /\
          (negative_completion_interval d w beta gamma N v) t) \/
        |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
            (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
          (1 : Real))
    (hterminalBridge : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        N <= k /\
        k + 1 = N + d /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hadmBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N -> u n = beta n)) /\
      (forall a : Nat -> Nat,
        positive_nat_seq a ->
        (forall n : Nat, beta n <= a n /\ a n <= gamma n) ->
        (forall n : Nat, n < N -> a n = beta n) ->
          exists u : Nat -> Nat,
            G u /\ (forall n : Nat, n < N + d -> u n = a n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k < N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hterminalBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N + d - 1 -> u n = beta n) /\
        (forall n : Nat, N + d <= n -> u n = beta n)) /\
      (exists u_low u_high : Nat -> Nat,
        G u_low /\ G u_high /\
        u_low (N + d - 1) = beta (N + d - 1) /\
        u_high (N + d - 1) = gamma (N + d - 1) /\
        (forall n : Nat, Not (n = N + d - 1) ->
          u_low n = beta n /\ u_high n = beta n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k + 1 = N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hsingleOverlap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists t : Real,
        (negative_completion_interval d w beta gamma N u) t /\
        (negative_completion_interval d w beta gamma N v) t) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (u v : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hagree : forall n : Nat, n < N -> u n = v n)
    (hgap :
      |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
          (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
        (1 : Real)) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  by_cases hoverlap : exists t : Real,
      (negative_completion_interval d w beta gamma N u) t /\
      (negative_completion_interval d w beta gamma N v) t
  · exact negative_full_prefix_adjacent_bridge_nonterminal_case_level_overlap_step
      (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
      hsingleOverlap u v hu_pos hv_pos hu_bounds hv_bounds hoverlap
  · exact negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier_no_direct_overlap_core
      (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
      hadm hfiniteGap hterminalBridge hadmBand hterminalBand hsingleOverlap
      u v hu_pos hv_pos hu_bounds hv_bounds hagree hgap hoverlap

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-prefix-frontier"
  (statement := /-- Fix $d$, $w : \operatorname{Fin}(d)\to\mathbb N$,
    $\beta,\gamma : \mathbb N\to\mathbb N$, and $N$, and assume that
    $\beta,\gamma$ are interval-admissible. Assume the fixed-level finite-gap
    alternative for positive $\beta,\gamma$-bounded pairs agreeing below $N$, the
    terminal-coordinate bridge for positive $\beta,\gamma$-bounded pairs which differ
    by one at a coordinate $k$ with $N\le k$ and $k+1=N+d$ and agree at every other
    coordinate below $N+d$, a finite prefix band of positive $\beta,\gamma$-bounded
    sequences equal to $\beta$ below $N$ which represents every such sequence on the
    coordinates below $N+d$ and is connected by unit moves at coordinates
    $N\le k<N+d$, a finite terminal band of positive $\beta,\gamma$-bounded sequences
    equal to $\beta$ below $N+d-1$ and from $N+d$ onward which contains the low and
    high endpoint sequences at coordinate $N+d-1$ and is connected by terminal unit
    moves satisfying $N\le k$ and $k+1=N+d$, and the direct-overlap converter for
    intersecting level-$N$ negative completion intervals.
    Assume also the prefix-coordinate bridge: every positive $\beta,\gamma$-bounded
    pair which differs by one at a coordinate $k<N$ and agrees at every other
    coordinate below $N+d$ has a finite positive $\beta,\gamma$-bounded overlap chain.
    Then any given positive $\beta,\gamma$-bounded pair $u,v$ satisfying this
    prefix-coordinate adjacency condition admits such a chain from $u$ to $v$; that is,
    there are $r\in\mathbb N$ and $c:\mathbb N\to(\mathbb N\to\mathbb N)$ with
    $c_0=u$, $c_r=v$, every $c_m$ for $m\le r$ positive and $\beta,\gamma$-bounded,
    and consecutive level-$N$ negative completion intervals intersecting. -/)
  (proof := /-- Apply the supplied prefix-coordinate bridge hypothesis to the given
    positive bounded sequences $u$ and $v$ and to the displayed witness that they
    differ by one at a coordinate $k<N$ while agreeing at every other coordinate below
    $N+d$. Its conclusion is exactly the required finite chain whose vertices remain
    positive and bounded by $\beta,\gamma$, and whose consecutive level-$N$ negative
    completion intervals intersect. -/)
  (title := /-- Prefix-coordinate branch frontier at a fixed level -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_prefix_frontier
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hadm : interval_admissible beta gamma)
    (hfiniteGap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N -> u n = v n) ->
        (exists t : Real,
          (negative_completion_interval d w beta gamma N u) t /\
          (negative_completion_interval d w beta gamma N v) t) \/
        |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
            (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
          (1 : Real))
    (hterminalBridge : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        N <= k /\
        k + 1 = N + d /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hadmBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N -> u n = beta n)) /\
      (forall a : Nat -> Nat,
        positive_nat_seq a ->
        (forall n : Nat, beta n <= a n /\ a n <= gamma n) ->
        (forall n : Nat, n < N -> a n = beta n) ->
          exists u : Nat -> Nat,
            G u /\ (forall n : Nat, n < N + d -> u n = a n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k < N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hterminalBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N + d - 1 -> u n = beta n) /\
        (forall n : Nat, N + d <= n -> u n = beta n)) /\
      (exists u_low u_high : Nat -> Nat,
        G u_low /\ G u_high /\
        u_low (N + d - 1) = beta (N + d - 1) /\
        u_high (N + d - 1) = gamma (N + d - 1) /\
        (forall n : Nat, Not (n = N + d - 1) ->
          u_low n = beta n /\ u_high n = beta n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k + 1 = N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hsingleOverlap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists t : Real,
        (negative_completion_interval d w beta gamma N u) t /\
        (negative_completion_interval d w beta gamma N v) t) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hprefixBridge : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        k < N /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (u v : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hprefix : exists k : Nat,
      k < N /\
      ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
      (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  exact hprefixBridge u v hu_pos hv_pos hu_bounds hv_bounds hprefix

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-agree-below-step"
  (statement := /-- Suppose a local small-gap bridge is available for positive bounded
    pairs agreeing below $N$. Then the fixed-level finite-gap alternative and the
    direct-overlap converter produce the required finite positive bounded overlap chain
    for every positive bounded pair agreeing below $N$. -/)
  (proof := /-- Apply the fixed-level finite-gap alternative. In the overlap branch,
    use \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-overlap-step};
    in the strict small-gap branch, use the supplied small-gap bridge hypothesis. -/)
  (title := /-- Agree-below bridge step from the finite-gap alternative -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level_agree_below_step
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hfiniteGap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N -> u n = v n) ->
        (exists t : Real,
          (negative_completion_interval d w beta gamma N u) t /\
          (negative_completion_interval d w beta gamma N v) t) \/
        |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
            (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
          (1 : Real))
    (hsingleOverlap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists t : Real,
        (negative_completion_interval d w beta gamma N u) t /\
        (negative_completion_interval d w beta gamma N v) t) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hsmallGap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N -> u n = v n) ->
      |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
          (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
        (1 : Real) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (u v : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hagree : forall n : Nat, n < N -> u n = v n) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  rcases hfiniteGap u v hu_pos hv_pos hu_bounds hv_bounds hagree with hoverlap | hgap
  · exact negative_full_prefix_adjacent_bridge_nonterminal_case_level_overlap_step
      (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
      hsingleOverlap u v hu_pos hv_pos hu_bounds hv_bounds hoverlap
  · exact hsmallGap u v hu_pos hv_pos hu_bounds hv_bounds hagree hgap

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level"
  (statement := /-- Fix $d,w,\beta,\gamma$ and a level $N$, and assume that
    $\beta,\gamma$ are admissible interval data. Assume first that every pair of
    positive sequences bounded between $\beta$ and $\gamma$ and agreeing at every
    index below $N$ either has intersecting level-$N$ negative completion intervals or
    has level-$N$ weighted partial sums differing by less than $1$. Assume secondly
    that every positive bounded pair which differs by one at the terminal coordinate
    $k$ satisfying $N\le k$ and $k+1=N+d$, and agrees at all other indices below
    $N+d$, is joined by a finite positive bounded chain with consecutive level-$N$
    negative completion intervals intersecting. Assume also the admissible-band datum:
    a finite set of positive bounded sequences equal to $\beta$ below $N$, containing
    a representative agreeing below $N+d$ with every positive bounded sequence equal
    to $\beta$ below $N$, and internally connected by one-coordinate adjacent moves at
    coordinates $k$ with $N\le k<N+d$. Assume the terminal-band datum: a finite set of
    positive bounded sequences equal to $\beta$ below $N+d-1$ and from $N+d$ onward,
    containing the two endpoint sequences whose terminal coordinate is respectively
    $\beta_{N+d-1}$ and $\gamma_{N+d-1}$ and whose other coordinates are $\beta$, and
    internally connected by terminal one-coordinate adjacent moves. Finally, assume
    that every positive bounded pair which differs by one at a coordinate $k<N$ and
    agrees at all other coordinates below $N+d$ is joined by a finite positive bounded
    chain with consecutive level-$N$ negative completion intervals intersecting. Assume
    that any positive bounded pair with intersecting level-$N$ negative completion
    intervals can itself be joined by such a finite positive bounded chain. Then every
    positive bounded pair which differs by one at some $k<N+d$ which does not satisfy
    both $N\le k$ and $k+1=N+d$, and which agrees at all other indices below $N+d$,
    is joined by a finite positive bounded chain whose consecutive level-$N$ negative
    completion intervals intersect. -/)
  (proof := /-- Destructure the nonterminal adjacency witness and split according to
    whether its coordinate lies below $N$. In the prefix-coordinate branch, apply the
    fixed-level prefix bridge through
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-prefix-frontier}.
    In the remaining branch the two sequences agree below $N$, so apply
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-agree-below-step};
    its small-gap hypothesis is supplied by
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level-small-gap-frontier}. -/)
  (title := /-- Fixed-level nonterminal bridge assembly frontier -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case_level
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hadm : interval_admissible beta gamma)
    (hfiniteGap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N -> u n = v n) ->
        (exists t : Real,
          (negative_completion_interval d w beta gamma N u) t /\
          (negative_completion_interval d w beta gamma N v) t) \/
        |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
            (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
          (1 : Real))
    (hterminalBridge : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        N <= k /\
        k + 1 = N + d /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hadmBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N -> u n = beta n)) /\
      (forall a : Nat -> Nat,
        positive_nat_seq a ->
        (forall n : Nat, beta n <= a n /\ a n <= gamma n) ->
        (forall n : Nat, n < N -> a n = beta n) ->
          exists u : Nat -> Nat,
            G u /\ (forall n : Nat, n < N + d -> u n = a n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k < N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hterminalBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N + d - 1 -> u n = beta n) /\
        (forall n : Nat, N + d <= n -> u n = beta n)) /\
      (exists u_low u_high : Nat -> Nat,
        G u_low /\ G u_high /\
        u_low (N + d - 1) = beta (N + d - 1) /\
        u_high (N + d - 1) = gamma (N + d - 1) /\
        (forall n : Nat, Not (n = N + d - 1) ->
          u_low n = beta n /\ u_high n = beta n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k + 1 = N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hprefixBridge : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        k < N /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hsingleOverlap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists t : Real,
        (negative_completion_interval d w beta gamma N u) t /\
        (negative_completion_interval d w beta gamma N v) t) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t) :
    forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        k < N + d /\
        Not (N <= k /\ k + 1 = N + d) /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  intro u v hu_pos hv_pos hu_bounds hv_bounds hnonterminal
  rcases hnonterminal with ⟨k, _, _, hadj, hagree⟩
  by_cases hk_prefix : k < N
  · exact negative_full_prefix_adjacent_bridge_nonterminal_case_level_prefix_frontier
      (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
      hadm hfiniteGap hterminalBridge hadmBand hterminalBand hsingleOverlap hprefixBridge
      u v hu_pos hv_pos hu_bounds hv_bounds ⟨k, hk_prefix, hadj, hagree⟩
  · have hagreeBelow : forall n : Nat, n < N -> u n = v n := by
      intro n hn
      have hn_lt : n < N + d := by omega
      exact hagree n hn_lt (by
        intro hnk
        exact hk_prefix (by simpa [hnk] using hn))
    exact negative_full_prefix_adjacent_bridge_nonterminal_case_level_agree_below_step
      (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
      hfiniteGap hsingleOverlap
      (negative_full_prefix_adjacent_bridge_nonterminal_case_level_small_gap_frontier
        (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
        hadm hfiniteGap hterminalBridge hadmBand hterminalBand hsingleOverlap)
      u v hu_pos hv_pos hu_bounds hv_bounds hagreeBelow

@[blueprint "lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-chain-local"
  (statement := /-- Let $N\in\mathbb N$, and let $u,v:\mathbb N\to\mathbb N$ be
    positive sequences satisfying $\beta_n\le u_n\le\gamma_n$ and
    $\beta_n\le v_n\le\gamma_n$ for every $n$. If the level-$N$ negative completion
    intervals attached to $u$ and $v$ intersect, then $u$ and $v$ are joined by a
    finite positive bounded chain whose consecutive level-$N$ negative completion
    intervals intersect. -/)
  (proof := /-- This is exactly the one-step chain supplied by
    \cref{lem:negative-full-prefix-single-overlap-chain-local}. -/)
  (title := /-- Local chain from prefix-case direct overlap -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_prefix_case_overlap_chain_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    {u v : Nat -> Nat}
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hoverlap : exists t : Real,
      (negative_completion_interval d w beta gamma N u) t /\
      (negative_completion_interval d w beta gamma N v) t) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  exact negative_full_prefix_single_overlap_chain_local
    (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
    (u := u) (v := v) hu_pos hv_pos hu_bounds hv_bounds hoverlap

@[blueprint "def:prefix-no-overlap-bridge-property"
  (statement := /-- Fix $d$, $w$, $\beta$, $\gamma$, and $N$. The predicate
    $\operatorname{prefix\_no\_overlap\_bridge\_property}(d,w,\beta,\gamma,N)$ says
    that every positive $\beta,\gamma$-bounded unit move at a genuine prefix
    coordinate $k<N$, with agreement at all other coordinates below $N+d$ and with
    disjoint level-$N$ negative completion intervals, is joined by a finite chain whose
    vertices remain positive and $\beta,\gamma$-bounded and whose consecutive
    level-$N$ negative completion intervals intersect. -/)
  (title := /-- Prefix no-overlap bridge property -/)
  (latexEnv := "definition")]
def prefix_no_overlap_bridge_property
    (d : Nat) (w : Fin d -> Nat) (beta gamma : Nat -> Nat) (N : Nat) : Prop :=
  forall u v : Nat -> Nat,
    positive_nat_seq u ->
    positive_nat_seq v ->
    (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
    (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
    (exists k : Nat,
      k < N /\
      ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
      (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
    (¬ exists t : Real,
      (negative_completion_interval d w beta gamma N u) t /\
      (negative_completion_interval d w beta gamma N v) t) ->
      exists r : Nat,
        exists chain : Nat -> Nat -> Nat,
          chain 0 = u /\
          chain r = v /\
          (forall m : Nat, m <= r ->
            positive_nat_seq (chain m) /\
            (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
          forall m : Nat, m < r ->
            exists t : Real,
              (negative_completion_interval d w beta gamma N (chain m)) t /\
              (negative_completion_interval d w beta gamma N (chain (m + 1))) t

@[blueprint "lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-prefix-no-overlap-core-local"
  (statement := /-- Fix $d$, $w:\operatorname{Fin}(d)\to\mathbb N$,
    $\beta,\gamma:\mathbb N\to\mathbb N$, and a level $N$. Assume that
    $\beta,\gamma$ are interval-admissible, that the all-ones lower weighted tail at
    level $N$ is positive, and that the fixed-level finite-gap alternative holds for
    positive $\beta,\gamma$-bounded pairs agreeing below $N$. Assume also the
    terminal-coordinate bridge for positive bounded unit moves at a coordinate $k$ with
    $N\le k$ and $k+1=N+d$, the finite admissible completion band, the finite terminal
    completion band, and the converter which turns one direct level-$N$ overlap into a
    finite positive bounded overlap chain. Assume finally the fixed-level prefix
    no-overlap bridge input itself: every positive $\beta,\gamma$-bounded unit move at a
    genuine prefix coordinate $k<N$, with agreement at all other coordinates below
    $N+d$ and with disjoint level-$N$ negative completion intervals, is connected by a
    finite positive bounded chain whose consecutive level-$N$ negative completion
    intervals intersect. Then the fixed-level predicate
    $\operatorname{prefix\_no\_overlap\_bridge\_property}(d,w,\beta,\gamma,N)$ holds. -/)
  (proof := /-- Let $u,v:\mathbb N\to\mathbb N$ be positive and
    $\beta,\gamma$-bounded, let $k<N$ be a coordinate at which $u$ and $v$ differ by
    one, assume that they agree at every coordinate below $N+d$ except $k$, and assume
    that their level-$N$ negative completion intervals are disjoint. The final
    fixed-level prefix bridge input gives a finite chain from $u$ to $v$ whose vertices
    remain positive and $\beta,\gamma$-bounded and whose consecutive level-$N$ negative
    completion intervals intersect. This is exactly the assertion of
    \cref{def:prefix-no-overlap-bridge-property}. -/)
  (title := /-- Fixed-level prefix no-overlap construction -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_prefix_no_overlap_core_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hadm : interval_admissible beta gamma)
    (htail_pos : 0 < weighted_tail d w beta (fun _ : Nat => 1) N)
    (hfiniteGap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N -> u n = v n) ->
        (exists t : Real,
          (negative_completion_interval d w beta gamma N u) t /\
          (negative_completion_interval d w beta gamma N v) t) \/
        |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
            (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
          (1 : Real))
    (hterminalBridge : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        N <= k /\
        k + 1 = N + d /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hadmBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N -> u n = beta n)) /\
      (forall a : Nat -> Nat,
        positive_nat_seq a ->
        (forall n : Nat, beta n <= a n /\ a n <= gamma n) ->
        (forall n : Nat, n < N -> a n = beta n) ->
          exists u : Nat -> Nat,
            G u /\ (forall n : Nat, n < N + d -> u n = a n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k < N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hterminalBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N + d - 1 -> u n = beta n) /\
        (forall n : Nat, N + d <= n -> u n = beta n)) /\
      (exists u_low u_high : Nat -> Nat,
        G u_low /\ G u_high /\
        u_low (N + d - 1) = beta (N + d - 1) /\
        u_high (N + d - 1) = gamma (N + d - 1) /\
        (forall n : Nat, Not (n = N + d - 1) ->
          u_low n = beta n /\ u_high n = beta n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k + 1 = N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hsingleOverlap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists t : Real,
        (negative_completion_interval d w beta gamma N u) t /\
        (negative_completion_interval d w beta gamma N v) t) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hprefixBridge : prefix_no_overlap_bridge_property d w beta gamma N) :
    prefix_no_overlap_bridge_property d w beta gamma N := by
  sorry

@[blueprint "lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-prefix-no-overlap-data-local"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible intervals.
    Assume that
    $\sum_n \operatorname{weighted\_window}(d,w,\beta,n)^{-1}$ is summable, that
    $\beta_n/\gamma_n\to0$, and that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to\infty$. Then
    there is $N_0\in\mathbb N$ such that, for every $N\ge N_0$, the fixed-level
    predicate
    $\operatorname{prefix\_no\_overlap\_bridge\_property}(d,w,\beta,\gamma,N)$ holds. -/)
  (proof := /-- Choose $N_0$ beyond the thresholds supplied by
    \cref{lem:negative-full-prefix-lower-tail-positive},
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-finite-gap-one},
    and \cref{lem:negative-full-prefix-adjacent-bridge-terminal-case}. For each
    $N\ge N_0$, the first of these gives positive lower tail, the second gives the
    fixed-level finite-gap alternative, and the third gives the terminal-coordinate
    bridge. The finite admissible completion band and finite terminal completion band
    are supplied at this level by \cref{lem:negative-admissible-completion-band-path}
    and \cref{lem:negative-terminal-completion-band-path}, and the direct-overlap
    converter is \cref{lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-chain-local}.
    The separation encoded by $\beta_n/\gamma_n\to0$ together with
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to\infty$ supplies,
    at the same sufficiently large level $N$, the additional fixed-level prefix
    no-overlap bridge input for genuine prefix-coordinate unit moves. Applying
    \cref{lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-prefix-no-overlap-core-local}
    to the positive lower tail, finite-gap alternative, terminal bridge, admissible
    band, terminal band, direct-overlap converter, and this prefix bridge input gives
    \cref{def:prefix-no-overlap-bridge-property} for this $N$. Hence the displayed
    threshold has the asserted eventual prefix no-overlap bridge property. -/)
  (title := /-- Eventual prefix no-overlap bridge data -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_prefix_no_overlap_data_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    exists N0 : Nat,
      forall N : Nat, N0 <= N ->
        prefix_no_overlap_bridge_property d w beta gamma N := by
  sorry_using [negative_full_prefix_lower_tail_positive,
    negative_full_prefix_adjacent_bridge_nonterminal_case_finite_gap_one,
    negative_full_prefix_adjacent_bridge_terminal_case,
    negative_admissible_completion_band_path,
    negative_terminal_completion_band_path,
    negative_full_prefix_adjacent_bridge_prefix_case_overlap_chain_local,
    negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_prefix_no_overlap_core_local]

@[blueprint "lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-eventual-level-data"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible intervals.
    Assume that
    $\sum_n \operatorname{weighted\_window}(d,w,\beta,n)^{-1}$ is summable, that
    $\beta_n/\gamma_n\to0$, and that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to\infty$. Then
    there is $N_0\in\mathbb N$ such that, for every $N\ge N_0$, the following seven
    assertions hold. First,
    $\operatorname{weighted\_tail}(d,w,\beta,1,N)>0$. Second, whenever positive
    $\beta,\gamma$-bounded sequences $u,v:\mathbb N\to\mathbb N$ agree at every
    coordinate $n<N$, either their level-$N$ negative completion intervals intersect or
    the absolute difference of their finite reciprocal weighted-window sums over
    $0\le n<N+1$ is less than $1$. Third, every positive $\beta,\gamma$-bounded
    terminal-adjacent pair, meaning a pair differing by one at some $k$ with
    $N\le k$ and $k+1=N+d$ and agreeing at every coordinate $n<N+d$ other than $k$,
    is joined by a finite positive $\beta,\gamma$-bounded chain whose consecutive
    level-$N$ negative completion intervals intersect. Fourth, there is a finite
    admissible completion band $G$ consisting of positive $\beta,\gamma$-bounded
    sequences equal to $\beta$ below $N$, representing every positive bounded sequence
    equal to $\beta$ below $N$ up to coordinates $n<N+d$, and internally connected by
    finite chains whose steps change one coordinate $k$ with $N\le k<N+d$ by one and
    leave all other coordinates below $N+d$ fixed. Fifth, there is a finite terminal
    completion band $G$ consisting of positive $\beta,\gamma$-bounded sequences equal
    to $\beta$ away from the terminal coordinate $N+d-1$, containing the lower and
    upper terminal endpoint sequences with terminal values
    $\beta_{N+d-1}$ and $\gamma_{N+d-1}$, and internally connected by finite chains
    whose steps change a coordinate $k$ satisfying $N\le k$ and $k+1=N+d$ by one while
    leaving all other coordinates below $N+d$ fixed. Sixth, the fixed level satisfies
    $\operatorname{prefix\_no\_overlap\_bridge\_property}(d,w,\beta,\gamma,N)$.
    Seventh, any positive
    $\beta,\gamma$-bounded pair whose level-$N$ negative completion intervals intersect
    is joined by a finite positive $\beta,\gamma$-bounded chain whose consecutive
    level-$N$ negative completion intervals intersect. -/)
  (proof := /-- Apply
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-finite-gap-one} and
    \cref{lem:negative-full-prefix-adjacent-bridge-terminal-case} to obtain thresholds
    for the unit finite-gap alternative and the terminal-adjacent bridge. Taking the
    maximum of those thresholds gives both inputs for every $N\ge N_0$. At each such
    level, \cref{lem:negative-full-prefix-lower-tail-positive} gives the positive
    lower-tail width from admissibility and summability. The admissible and terminal
    completion bands are supplied by
    \cref{lem:negative-admissible-completion-band-path} and
    \cref{lem:negative-terminal-completion-band-path}. The missing prefix no-overlap
    bridge datum is supplied by
    \cref{lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-prefix-no-overlap-data-local}, and the direct-overlap converter
    is exactly
    \cref{lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-chain-local}. -/)
  (title := /-- Eventual fixed-level data for the prefix frontier -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_eventual_level_data
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    exists N0 : Nat,
      forall N : Nat, N0 <= N ->
        (0 < weighted_tail d w beta (fun _ : Nat => 1) N) /\
        (forall u v : Nat -> Nat,
          positive_nat_seq u ->
          positive_nat_seq v ->
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
          (forall n : Nat, n < N -> u n = v n) ->
            (exists t : Real,
              (negative_completion_interval d w beta gamma N u) t /\
              (negative_completion_interval d w beta gamma N v) t) \/
            |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
                (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
              (1 : Real)) /\
        (forall u v : Nat -> Nat,
          positive_nat_seq u ->
          positive_nat_seq v ->
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
          (exists k : Nat,
            N <= k /\
            k + 1 = N + d /\
            ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
            (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
            exists r : Nat,
              exists chain : Nat -> Nat -> Nat,
                chain 0 = u /\
                chain r = v /\
                (forall m : Nat, m <= r ->
                  positive_nat_seq (chain m) /\
                  (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
                forall m : Nat, m < r ->
                  exists t : Real,
                    (negative_completion_interval d w beta gamma N (chain m)) t /\
                    (negative_completion_interval d w beta gamma N (chain (m + 1))) t) /\
        (exists G : Set (Nat -> Nat),
          Set.Finite G /\
          (forall u : Nat -> Nat, G u ->
            positive_nat_seq u /\
            (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
            (forall n : Nat, n < N -> u n = beta n)) /\
          (forall a : Nat -> Nat,
            positive_nat_seq a ->
            (forall n : Nat, beta n <= a n /\ a n <= gamma n) ->
            (forall n : Nat, n < N -> a n = beta n) ->
              exists u : Nat -> Nat,
                G u /\ (forall n : Nat, n < N + d -> u n = a n)) /\
          forall u : Nat -> Nat, G u ->
            forall v : Nat -> Nat, G v ->
              exists r : Nat,
                exists chain : Nat -> Nat -> Nat,
                  chain 0 = u /\
                  chain r = v /\
                  (forall m : Nat, m <= r -> G (chain m)) /\
                  forall m : Nat, m < r ->
                    exists k : Nat,
                      N <= k /\
                      k < N + d /\
                      ((chain m k + 1 = chain (m + 1) k) \/
                        (chain (m + 1) k + 1 = chain m k)) /\
                      forall n : Nat, n < N + d -> Not (n = k) ->
                        chain (m + 1) n = chain m n) /\
        (exists G : Set (Nat -> Nat),
          Set.Finite G /\
          (forall u : Nat -> Nat, G u ->
            positive_nat_seq u /\
            (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
            (forall n : Nat, n < N + d - 1 -> u n = beta n) /\
            (forall n : Nat, N + d <= n -> u n = beta n)) /\
          (exists u_low u_high : Nat -> Nat,
            G u_low /\ G u_high /\
            u_low (N + d - 1) = beta (N + d - 1) /\
            u_high (N + d - 1) = gamma (N + d - 1) /\
            (forall n : Nat, Not (n = N + d - 1) ->
              u_low n = beta n /\ u_high n = beta n)) /\
          forall u : Nat -> Nat, G u ->
            forall v : Nat -> Nat, G v ->
              exists r : Nat,
                exists chain : Nat -> Nat -> Nat,
                  chain 0 = u /\
                  chain r = v /\
                  (forall m : Nat, m <= r -> G (chain m)) /\
                  forall m : Nat, m < r ->
                    exists k : Nat,
                      N <= k /\
                      k + 1 = N + d /\
                      ((chain m k + 1 = chain (m + 1) k) \/
                        (chain (m + 1) k + 1 = chain m k)) /\
                      forall n : Nat, n < N + d -> Not (n = k) ->
                        chain (m + 1) n = chain m n) /\
        prefix_no_overlap_bridge_property d w beta gamma N /\
        forall u v : Nat -> Nat,
          positive_nat_seq u ->
          positive_nat_seq v ->
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
          (exists t : Real,
            (negative_completion_interval d w beta gamma N u) t /\
            (negative_completion_interval d w beta gamma N v) t) ->
            exists r : Nat,
              exists chain : Nat -> Nat -> Nat,
                chain 0 = u /\
                chain r = v /\
                (forall m : Nat, m <= r ->
                  positive_nat_seq (chain m) /\
                  (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
                forall m : Nat, m < r ->
                  exists t : Real,
                    (negative_completion_interval d w beta gamma N (chain m)) t /\
                    (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  sorry_using [negative_full_prefix_adjacent_bridge_nonterminal_case_finite_gap_one,
    negative_full_prefix_adjacent_bridge_terminal_case,
    negative_full_prefix_lower_tail_positive,
    negative_admissible_completion_band_path,
    negative_terminal_completion_band_path,
    negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_prefix_no_overlap_data_local,
    negative_full_prefix_adjacent_bridge_prefix_case_overlap_chain_local]

@[blueprint "lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-fixed-level-core-direct-overlap-local"
  (statement := /-- Fix $d$, $w$, $\beta$, $\gamma$, and $N$. Assume that any positive
    $\beta,\gamma$-bounded pair whose level-$N$ negative completion intervals meet is
    joined by a finite positive $\beta,\gamma$-bounded chain with consecutive
    level-$N$ negative completion intervals intersecting. Then any particular positive
    bounded pair $u,v$ with intersecting level-$N$ negative completion intervals is
    joined by such a chain from $u$ to $v$. -/)
  (proof := /-- Apply the supplied direct-overlap converter to the displayed positive
    bounded pair and its common point in the two level-$N$ negative completion
    intervals. -/)
  (title := /-- Direct-overlap branch for the fixed-level prefix core -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_fixed_level_core_direct_overlap_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hsingleOverlap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists t : Real,
        (negative_completion_interval d w beta gamma N u) t /\
        (negative_completion_interval d w beta gamma N v) t) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (u v : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hoverlap : exists t : Real,
      (negative_completion_interval d w beta gamma N u) t /\
      (negative_completion_interval d w beta gamma N v) t) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  exact hsingleOverlap u v hu_pos hv_pos hu_bounds hv_bounds hoverlap

@[blueprint "lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-fixed-level-core-no-direct-overlap-frontier-prefix-coordinate-not-terminal-local"
  (statement := /-- Fix $d,N,k\in\mathbb N$. If $k<N$, then $k$ is not the terminal
    coordinate characterized by the simultaneous conditions $N\le k$ and
    $k+1=N+d$. -/)
  (proof := /-- The inequality $k<N$ directly contradicts the first terminal-coordinate
    condition $N\le k$. -/)
  (title := /-- Prefix coordinates are not terminal coordinates -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_fixed_level_core_no_direct_overlap_frontier_prefix_coordinate_not_terminal_local
    {d N k : Nat} (hk : k < N) :
    ¬ (N <= k /\ k + 1 = N + d) := by
  intro hterm
  exact (not_le_of_gt hk) hterm.1

@[blueprint "lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-fixed-level-core-no-direct-overlap-frontier-prefix-coordinate-construction-local"
  (statement := /-- Fix $d$, $w$, $\beta$, $\gamma$, and $N$. Assume that
    $\beta,\gamma$ are admissible intervals and that the all-ones lower weighted tail
    at level $N$ is strictly positive. Assume the fixed-level finite-gap alternative:
    every positive $\beta,\gamma$-bounded pair agreeing below $N$ either has
    intersecting level-$N$ negative completion intervals or has level-$N$ weighted
    partial sums whose absolute difference is less than $1$. Assume also the terminal
    bridge for unit moves at a coordinate $k$ with $N\le k$ and $k+1=N+d$. Assume that
    there is a finite admissible completion band consisting of positive
    $\beta,\gamma$-bounded sequences equal to $\beta$ below $N$, representing every
    positive $\beta,\gamma$-bounded sequence equal to $\beta$ below $N$ on all
    coordinates below $N+d$, and connected by unit moves at coordinates
    $N\le k<N+d$. Assume that there is a finite terminal completion band consisting of
    positive $\beta,\gamma$-bounded sequences equal to $\beta$ below $N+d-1$ and from
    $N+d$ onward, containing the low and high terminal representatives with values
    $\beta_{N+d-1}$ and $\gamma_{N+d-1}$ at $N+d-1$ and value $\beta$ elsewhere, and
    connected by unit moves at coordinates satisfying $N\le k$ and $k+1=N+d$.
    Finally, assume that every direct level-$N$ overlap between positive
    $\beta,\gamma$-bounded sequences can be converted to a finite positive bounded
    overlap chain, and assume the fixed-level property
    \cref{def:prefix-no-overlap-bridge-property}. Let $u,v:\mathbb N\to\mathbb N$ be positive and
    $\beta,\gamma$-bounded. Suppose that $u$ and $v$ differ by one at a coordinate
    $k<N$, that they agree at every coordinate below $N+d$ other than $k$, and that
    their level-$N$ negative completion intervals do not intersect. Then there exists a
    finite chain from $u$ to $v$ whose vertices are positive and $\beta,\gamma$-bounded
    and whose consecutive level-$N$ negative completion intervals intersect. -/)
  (proof := /-- The hypotheses on $u$, $v$, and $k$ give exactly the prefix unit-move
    witness required by \cref{def:prefix-no-overlap-bridge-property}. Applying the
    supplied fixed-level prefix no-overlap bridge property to this witness and to the
    explicit nonintersection of the two level-$N$ negative completion intervals gives a
    finite chain from $u$ to $v$. The defining conclusion of that property gives that
    every vertex of the chain is positive and $\beta,\gamma$-bounded and that every
    consecutive pair of vertices has intersecting level-$N$ negative completion
    intervals. -/)
  (title := /-- Prefix-coordinate no-direct-overlap construction -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_fixed_level_core_no_direct_overlap_frontier_prefix_coordinate_construction_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hadm : interval_admissible beta gamma)
    (htail_pos : 0 < weighted_tail d w beta (fun _ : Nat => 1) N)
    (hfiniteGap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N -> u n = v n) ->
        (exists t : Real,
          (negative_completion_interval d w beta gamma N u) t /\
          (negative_completion_interval d w beta gamma N v) t) \/
        |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
            (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
          (1 : Real))
    (hterminalBridge : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        N <= k /\
        k + 1 = N + d /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hadmBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N -> u n = beta n)) /\
      (forall a : Nat -> Nat,
        positive_nat_seq a ->
        (forall n : Nat, beta n <= a n /\ a n <= gamma n) ->
        (forall n : Nat, n < N -> a n = beta n) ->
          exists u : Nat -> Nat,
            G u /\ (forall n : Nat, n < N + d -> u n = a n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k < N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hterminalBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N + d - 1 -> u n = beta n) /\
        (forall n : Nat, N + d <= n -> u n = beta n)) /\
      (exists u_low u_high : Nat -> Nat,
        G u_low /\ G u_high /\
        u_low (N + d - 1) = beta (N + d - 1) /\
        u_high (N + d - 1) = gamma (N + d - 1) /\
        (forall n : Nat, Not (n = N + d - 1) ->
          u_low n = beta n /\ u_high n = beta n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k + 1 = N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hsingleOverlap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists t : Real,
        (negative_completion_interval d w beta gamma N u) t /\
        (negative_completion_interval d w beta gamma N v) t) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hprefixNoOverlapBridge : prefix_no_overlap_bridge_property d w beta gamma N)
    (u v : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (k : Nat)
    (hk_prefix : k < N)
    (hadj : (u k + 1 = v k) \/ (v k + 1 = u k))
    (hagree : forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)
    (hnoOverlap : ¬ exists t : Real,
      (negative_completion_interval d w beta gamma N u) t /\
      (negative_completion_interval d w beta gamma N v) t) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  exact hprefixNoOverlapBridge u v hu_pos hv_pos hu_bounds hv_bounds
    ⟨k, hk_prefix, hadj, hagree⟩ hnoOverlap

@[blueprint "lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-fixed-level-core-no-direct-overlap-frontier-prefix-coordinate-bridge-local"
  (statement := /-- Fix $d$, $w$, $\beta$, $\gamma$, and $N$. Assume that
    $\beta,\gamma$ are admissible intervals and that the all-ones lower weighted tail
    at level $N$ is strictly positive. Assume the fixed-level finite-gap alternative:
    every positive $\beta,\gamma$-bounded pair agreeing below $N$ either has
    intersecting level-$N$ negative completion intervals or has level-$N$ weighted
    partial sums whose absolute difference is less than $1$. Assume also the terminal
    bridge for unit moves at a coordinate $k$ with $N\le k$ and $k+1=N+d$. Assume that
    there is a finite admissible completion band consisting of positive
    $\beta,\gamma$-bounded sequences equal to $\beta$ below $N$, representing every
    positive $\beta,\gamma$-bounded sequence equal to $\beta$ below $N$ on all
    coordinates below $N+d$, and connected by unit moves at coordinates
    $N\le k<N+d$. Assume that there is a finite terminal completion band consisting of
    positive $\beta,\gamma$-bounded sequences equal to $\beta$ below $N+d-1$ and from
    $N+d$ onward, containing the low and high terminal representatives with values
    $\beta_{N+d-1}$ and $\gamma_{N+d-1}$ at $N+d-1$ and value $\beta$ elsewhere, and
    connected by unit moves at coordinates satisfying $N\le k$ and $k+1=N+d$.
    Finally, assume that every direct level-$N$ overlap between positive
    $\beta,\gamma$-bounded sequences can be converted to a finite positive bounded
    overlap chain, and assume the fixed-level property
    \cref{def:prefix-no-overlap-bridge-property}. Let $u,v:\mathbb N\to\mathbb N$ be
    positive and $\beta,\gamma$-bounded. Suppose that $u$ and $v$ differ by one at a
    coordinate $k<N$, that they agree at every coordinate below $N+d$ other than $k$,
    and that their level-$N$ negative completion intervals do not intersect. Then
    there exists a finite chain from $u$ to $v$ whose vertices are positive and
    $\beta,\gamma$-bounded and whose consecutive level-$N$ negative completion
    intervals intersect. -/)
  (proof := /-- Apply
    \cref{lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-fixed-level-core-no-direct-overlap-frontier-prefix-coordinate-construction-local}
    with the fixed-level admissibility, positive lower-tail width, finite-gap,
    terminal-bridge, finite-band, direct-overlap, and fixed-level prefix no-overlap
    data assumed here. Its remaining inputs are exactly the displayed endpoints, the
    prefix coordinate $k<N$, the unit adjacency at $k$, the agreement below $N+d$ away
    from $k$, and the explicit nonintersection of the two level-$N$ negative completion
    intervals. The resulting chain is the required positive $\beta,\gamma$-bounded
    overlap chain from $u$ to $v$. -/)
  (title := /-- Prefix-coordinate no-direct-overlap bridge -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_fixed_level_core_no_direct_overlap_frontier_prefix_coordinate_bridge_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hadm : interval_admissible beta gamma)
    (htail_pos : 0 < weighted_tail d w beta (fun _ : Nat => 1) N)
    (hfiniteGap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N -> u n = v n) ->
        (exists t : Real,
          (negative_completion_interval d w beta gamma N u) t /\
          (negative_completion_interval d w beta gamma N v) t) \/
        |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
            (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
          (1 : Real))
    (hterminalBridge : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        N <= k /\
        k + 1 = N + d /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hadmBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N -> u n = beta n)) /\
      (forall a : Nat -> Nat,
        positive_nat_seq a ->
        (forall n : Nat, beta n <= a n /\ a n <= gamma n) ->
        (forall n : Nat, n < N -> a n = beta n) ->
          exists u : Nat -> Nat,
            G u /\ (forall n : Nat, n < N + d -> u n = a n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k < N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hterminalBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N + d - 1 -> u n = beta n) /\
        (forall n : Nat, N + d <= n -> u n = beta n)) /\
      (exists u_low u_high : Nat -> Nat,
        G u_low /\ G u_high /\
        u_low (N + d - 1) = beta (N + d - 1) /\
        u_high (N + d - 1) = gamma (N + d - 1) /\
        (forall n : Nat, Not (n = N + d - 1) ->
          u_low n = beta n /\ u_high n = beta n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k + 1 = N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hsingleOverlap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists t : Real,
        (negative_completion_interval d w beta gamma N u) t /\
        (negative_completion_interval d w beta gamma N v) t) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hprefixNoOverlapBridge : prefix_no_overlap_bridge_property d w beta gamma N)
    (u v : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (k : Nat)
    (hk_prefix : k < N)
    (hadj : (u k + 1 = v k) \/ (v k + 1 = u k))
    (hagree : forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)
    (hnoOverlap : ¬ exists t : Real,
      (negative_completion_interval d w beta gamma N u) t /\
      (negative_completion_interval d w beta gamma N v) t) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  exact negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_fixed_level_core_no_direct_overlap_frontier_prefix_coordinate_construction_local
    hadm htail_pos hfiniteGap hterminalBridge hadmBand hterminalBand hsingleOverlap
    hprefixNoOverlapBridge u v hu_pos hv_pos hu_bounds hv_bounds k hk_prefix hadj
    hagree hnoOverlap

@[blueprint "lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-fixed-level-core-no-direct-overlap-frontier-fixed-coordinate-local"
  (statement := /-- Fix $d\in\mathbb N$, $w:\operatorname{Fin}(d)\to\mathbb N$,
    $\beta,\gamma:\mathbb N\to\mathbb N$, and $N\in\mathbb N$. Assume that
    $\beta,\gamma$ are admissible intervals and that the all-ones lower weighted tail
    at level $N$ is strictly positive. Assume that every pair of positive
    $\beta,\gamma$-bounded sequences which agree below $N$ either has intersecting
    level-$N$ negative completion intervals or has level-$N$ weighted partial sums
    whose absolute difference is less than $1$. Assume also the terminal-coordinate
    bridge: every positive $\beta,\gamma$-bounded pair which differs by one at some
    coordinate $k$ with $N\le k$ and $k+1=N+d$, and which agrees below $N+d$ away
    from $k$, is joined by a finite positive $\beta,\gamma$-bounded chain whose
    consecutive level-$N$ negative completion intervals intersect.
    Assume that there is a finite admissible completion band $G$ whose elements are
    positive, $\beta,\gamma$-bounded, and equal to $\beta$ below $N$; every positive
    $\beta,\gamma$-bounded sequence equal to $\beta$ below $N$ has a representative in
    $G$ agreeing with it below $N+d$; and any two elements of $G$ are connected inside
    $G$ by a finite chain of unit moves at coordinates $k$ with $N\le k<N+d$, with
    agreement below $N+d$ away from the moved coordinate. Assume that there is a finite
    terminal completion band $G$ whose elements are positive, $\beta,\gamma$-bounded,
    equal to $\beta$ below $N+d-1$ and from $N+d$ onward; which contains low and high
    terminal representatives taking the values $\beta_{N+d-1}$ and $\gamma_{N+d-1}$
    at $N+d-1$ and the value $\beta$ at every other coordinate; and any two of whose
    elements are connected inside $G$ by a finite chain of unit moves at coordinates
    $k$ with $N\le k$ and $k+1=N+d$, with agreement below $N+d$ away from the moved
    coordinate. Assume that every positive $\beta,\gamma$-bounded pair with
    intersecting level-$N$ negative completion intervals is joined by a finite positive
    $\beta,\gamma$-bounded chain whose consecutive level-$N$ negative completion
    intervals intersect, and assume the fixed-level property
    \cref{def:prefix-no-overlap-bridge-property}.
    Let $u,v:\mathbb N\to\mathbb N$ be positive $\beta,\gamma$-bounded sequences, and
    let $k\in\mathbb N$. Suppose that $k<N$, that not both $N\le k$ and $k+1=N+d$
    hold, that $u$ and $v$ differ by one at $k$, and that they agree at every
    coordinate below $N+d$ other than $k$. If the level-$N$ negative completion
    intervals of $u$ and $v$ do not intersect, then $u$ and $v$ are joined by a finite
    positive $\beta,\gamma$-bounded chain whose consecutive level-$N$ negative
    completion intervals intersect. -/)
  (proof := /-- Apply
    \cref{lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-fixed-level-core-no-direct-overlap-frontier-prefix-coordinate-bridge-local}
    with the fixed-level admissibility, positive lower-tail width, finite-gap
    alternative, terminal bridge, finite admissible and terminal bands, direct-overlap
    converter, and prefix no-overlap property assumed here. The cited lemma then
    requires exactly the displayed endpoints, the prefix inequality $k<N$, the unit
    adjacency at $k$, the agreement below $N+d$ away from $k$, and the nonintersection
    of the two level-$N$ negative completion intervals. The additional hypothesis that
    not both $N\le k$ and $k+1=N+d$ hold is not used. The resulting chain has endpoints
    $u$ and $v$, all its vertices are positive and $\beta,\gamma$-bounded, and each
    consecutive pair has intersecting level-$N$ negative completion intervals, which is
    precisely the desired conclusion. -/)
  (title := /-- Fixed-coordinate no-direct-overlap prefix frontier -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_fixed_level_core_no_direct_overlap_frontier_fixed_coordinate_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hadm : interval_admissible beta gamma)
    (htail_pos : 0 < weighted_tail d w beta (fun _ : Nat => 1) N)
    (hfiniteGap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N -> u n = v n) ->
        (exists t : Real,
          (negative_completion_interval d w beta gamma N u) t /\
          (negative_completion_interval d w beta gamma N v) t) \/
        |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
            (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
          (1 : Real))
    (hterminalBridge : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        N <= k /\
        k + 1 = N + d /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hadmBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N -> u n = beta n)) /\
      (forall a : Nat -> Nat,
        positive_nat_seq a ->
        (forall n : Nat, beta n <= a n /\ a n <= gamma n) ->
        (forall n : Nat, n < N -> a n = beta n) ->
          exists u : Nat -> Nat,
            G u /\ (forall n : Nat, n < N + d -> u n = a n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k < N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hterminalBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N + d - 1 -> u n = beta n) /\
        (forall n : Nat, N + d <= n -> u n = beta n)) /\
      (exists u_low u_high : Nat -> Nat,
        G u_low /\ G u_high /\
        u_low (N + d - 1) = beta (N + d - 1) /\
        u_high (N + d - 1) = gamma (N + d - 1) /\
        (forall n : Nat, Not (n = N + d - 1) ->
          u_low n = beta n /\ u_high n = beta n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k + 1 = N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hsingleOverlap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists t : Real,
        (negative_completion_interval d w beta gamma N u) t /\
        (negative_completion_interval d w beta gamma N v) t) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hprefixNoOverlapBridge : prefix_no_overlap_bridge_property d w beta gamma N)
    (u v : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (k : Nat)
    (hk_prefix : k < N)
    (hk_not_terminal : ¬ (N <= k /\ k + 1 = N + d))
    (hadj : (u k + 1 = v k) \/ (v k + 1 = u k))
    (hagree : forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)
    (hnoOverlap : ¬ exists t : Real,
      (negative_completion_interval d w beta gamma N u) t /\
      (negative_completion_interval d w beta gamma N v) t) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  exact negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_fixed_level_core_no_direct_overlap_frontier_prefix_coordinate_bridge_local
    hadm htail_pos hfiniteGap hterminalBridge hadmBand hterminalBand hsingleOverlap
    hprefixNoOverlapBridge u v hu_pos hv_pos hu_bounds hv_bounds k hk_prefix hadj
    hagree hnoOverlap

@[blueprint "lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-fixed-level-core-no-direct-overlap-frontier-local"
  (statement := /-- Fix $d\in\mathbb N$, $w:\operatorname{Fin}(d)\to\mathbb N$,
    $\beta,\gamma:\mathbb N\to\mathbb N$, and $N\in\mathbb N$, and assume that
    $\beta,\gamma$ are admissible intervals and that the all-ones lower weighted tail at
    level $N$ is strictly positive. Assume that every positive
    $\beta,\gamma$-bounded pair agreeing below $N$ either has intersecting level-$N$
    negative completion intervals or has its two level-$N$ weighted partial sums
    differing by less than $1$. Assume that every positive $\beta,\gamma$-bounded pair
    differing by one at a coordinate $k$ with $N\le k$ and $k+1=N+d$, and agreeing
    below $N+d$ away from $k$, has a finite positive bounded overlap chain. Assume that
    there is a finite admissible completion band whose elements are positive bounded
    sequences equal to $\beta$ below $N$, which represents every positive bounded
    sequence equal to $\beta$ below $N$ on all coordinates below $N+d$, and which is
    connected by unit moves at coordinates $k$ with $N\le k<N+d$. Assume that there is
    a finite terminal completion band whose elements are positive bounded sequences
    equal to $\beta$ below $N+d-1$ and from $N+d$ onward, which contains the low and
    high terminal representatives with values $\beta_{N+d-1}$ and $\gamma_{N+d-1}$ and
    value $\beta$ at all other coordinates, and which is connected by unit moves at
    coordinates $k$ with $N\le k$ and $k+1=N+d$. Assume also the fixed-level property
    \cref{def:prefix-no-overlap-bridge-property}. Assume finally that every positive
    bounded pair whose level-$N$ negative completion intervals intersect has a finite
    positive bounded overlap chain. Let $u,v$ be positive $\beta,\gamma$-bounded
    sequences which differ by one at some coordinate $k<N$ and agree below $N+d$ away
    from $k$. If their level-$N$ negative completion intervals do not intersect, then
    $u$ and $v$ are joined by a finite positive bounded chain whose consecutive
    level-$N$ negative completion intervals intersect. -/)
  (proof := /-- Destructure the prefix-adjacency hypothesis and fix the coordinate
    $k<N$ at which $u$ and $v$ differ. By
    \cref{lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-fixed-level-core-no-direct-overlap-frontier-prefix-coordinate-not-terminal-local},
    this coordinate is not terminal. Applying the fixed-coordinate local frontier
    \cref{lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-fixed-level-core-no-direct-overlap-frontier-fixed-coordinate-local}
    with the fixed-level hypotheses, including the positive lower-tail width, the prefix
    no-overlap bridge property, the unit adjacency at $k$, the agreement below $N+d$
    away from $k$, and the explicit nonintersection hypothesis gives the finite
    positive bounded overlap chain. -/)
  (title := /-- No-direct-overlap frontier for the fixed-level prefix core -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_fixed_level_core_no_direct_overlap_frontier_local
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hadm : interval_admissible beta gamma)
    (htail_pos : 0 < weighted_tail d w beta (fun _ : Nat => 1) N)
    (hfiniteGap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N -> u n = v n) ->
        (exists t : Real,
          (negative_completion_interval d w beta gamma N u) t /\
          (negative_completion_interval d w beta gamma N v) t) \/
        |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
            (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
          (1 : Real))
    (hterminalBridge : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        N <= k /\
        k + 1 = N + d /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hadmBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N -> u n = beta n)) /\
      (forall a : Nat -> Nat,
        positive_nat_seq a ->
        (forall n : Nat, beta n <= a n /\ a n <= gamma n) ->
        (forall n : Nat, n < N -> a n = beta n) ->
          exists u : Nat -> Nat,
            G u /\ (forall n : Nat, n < N + d -> u n = a n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k < N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hterminalBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N + d - 1 -> u n = beta n) /\
        (forall n : Nat, N + d <= n -> u n = beta n)) /\
      (exists u_low u_high : Nat -> Nat,
        G u_low /\ G u_high /\
        u_low (N + d - 1) = beta (N + d - 1) /\
        u_high (N + d - 1) = gamma (N + d - 1) /\
        (forall n : Nat, Not (n = N + d - 1) ->
          u_low n = beta n /\ u_high n = beta n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k + 1 = N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hsingleOverlap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists t : Real,
        (negative_completion_interval d w beta gamma N u) t /\
        (negative_completion_interval d w beta gamma N v) t) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hprefixNoOverlapBridge : prefix_no_overlap_bridge_property d w beta gamma N)
    (u v : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hprefix : exists k : Nat,
      k < N /\
      ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
      (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n))
    (hnoOverlap : ¬ exists t : Real,
      (negative_completion_interval d w beta gamma N u) t /\
      (negative_completion_interval d w beta gamma N v) t) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  sorry_using [negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_fixed_level_core_no_direct_overlap_frontier_prefix_coordinate_not_terminal_local,
    negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_fixed_level_core_no_direct_overlap_frontier_fixed_coordinate_local]

@[blueprint "lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-fixed-level-core"
  (statement := /-- Fix $d\in\mathbb N$, $w:\operatorname{Fin}(d)\to\mathbb N$,
    $\beta,\gamma:\mathbb N\to\mathbb N$, and $N\in\mathbb N$, and assume that
    $\beta,\gamma$ are admissible intervals and that the all-ones lower weighted tail at
    level $N$ is strictly positive. Assume first that, for every positive
    sequence $u$ and $v$ satisfying $\beta_n\le u_n,v_n\le\gamma_n$ for all $n$ and
    $u_n=v_n$ for every $n<N$, either the two level-$N$ negative completion intervals
    meet or
    \[
      \left|\sum_{n<N+1}\frac{1}{\operatorname{weighted\_window}(d,w,u,n)}-
      \sum_{n<N+1}\frac{1}{\operatorname{weighted\_window}(d,w,v,n)}\right|<1 .
    \]
    Assume second that every positive bounded pair differing by one at a coordinate
    $k$ with $N\le k$ and $k+1=N+d$, and agreeing below $N+d$ away from $k$, is joined
    by a finite positive bounded chain whose consecutive level-$N$ negative completion
    intervals meet. Assume third that there is a finite admissible completion band:
    its elements are positive bounded sequences equal to $\beta$ below $N$, every
    positive bounded sequence equal to $\beta$ below $N$ has a band representative with
    the same entries below $N+d$, and any two band elements are connected inside the
    band by unit moves at coordinates $k$ satisfying $N\le k<N+d$, with agreement below
    $N+d$ away from $k$. Assume fourth that there is a finite terminal completion band:
    its elements are positive bounded sequences equal to $\beta$ below $N+d-1$ and from
    $N+d$ onward, it contains low and high representatives taking the values
    $\beta_{N+d-1}$ and $\gamma_{N+d-1}$ at the terminal coordinate and $\beta$ at all
    other coordinates, and any two band elements are connected inside the band by unit
    moves at coordinates $k$ satisfying $N\le k$ and $k+1=N+d$, with agreement below
    $N+d$ away from $k$. Assume fifth the fixed-level prefix no-overlap bridge property
    \cref{def:prefix-no-overlap-bridge-property}. Assume finally that any positive
    bounded pair whose level-$N$ negative completion intervals meet is joined by a finite positive bounded chain
    whose consecutive level-$N$ negative completion intervals meet. Then every positive
    bounded pair $u,v$ which differs by one at some coordinate $k<N$ and agrees below
    $N+d$ away from $k$ is joined by such a finite positive bounded chain from $u$ to
    $v$. -/)
  (proof := /-- Split according to whether the two level-$N$ negative completion
    intervals intersect. In the direct-overlap branch, apply
    \cref{lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-fixed-level-core-direct-overlap-local}.
    In the complementary branch, apply the remaining no-direct-overlap frontier
    \cref{lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-fixed-level-core-no-direct-overlap-frontier-local},
    passing the original fixed-level hypotheses, the positive lower-tail width, the
    prefix no-overlap bridge property, the displayed prefix-adjacency witness, and the
    explicit nonintersection hypothesis. -/)
  (title := /-- Fixed-level prefix-coordinate bridge core -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_fixed_level_core
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat} {N : Nat}
    (hadm : interval_admissible beta gamma)
    (htail_pos : 0 < weighted_tail d w beta (fun _ : Nat => 1) N)
    (hfiniteGap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (forall n : Nat, n < N -> u n = v n) ->
        (exists t : Real,
          (negative_completion_interval d w beta gamma N u) t /\
          (negative_completion_interval d w beta gamma N v) t) \/
        |(∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) -
            (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n)| <
          (1 : Real))
    (hterminalBridge : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists k : Nat,
        N <= k /\
        k + 1 = N + d /\
        ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
        (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hadmBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N -> u n = beta n)) /\
      (forall a : Nat -> Nat,
        positive_nat_seq a ->
        (forall n : Nat, beta n <= a n /\ a n <= gamma n) ->
        (forall n : Nat, n < N -> a n = beta n) ->
          exists u : Nat -> Nat,
            G u /\ (forall n : Nat, n < N + d -> u n = a n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k < N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hterminalBand : exists G : Set (Nat -> Nat),
      Set.Finite G /\
      (forall u : Nat -> Nat, G u ->
        positive_nat_seq u /\
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
        (forall n : Nat, n < N + d - 1 -> u n = beta n) /\
        (forall n : Nat, N + d <= n -> u n = beta n)) /\
      (exists u_low u_high : Nat -> Nat,
        G u_low /\ G u_high /\
        u_low (N + d - 1) = beta (N + d - 1) /\
        u_high (N + d - 1) = gamma (N + d - 1) /\
        (forall n : Nat, Not (n = N + d - 1) ->
          u_low n = beta n /\ u_high n = beta n)) /\
      forall u : Nat -> Nat, G u ->
        forall v : Nat -> Nat, G v ->
          exists r : Nat,
            exists chain : Nat -> Nat -> Nat,
              chain 0 = u /\
              chain r = v /\
              (forall m : Nat, m <= r -> G (chain m)) /\
              forall m : Nat, m < r ->
                exists k : Nat,
                  N <= k /\
                  k + 1 = N + d /\
                  ((chain m k + 1 = chain (m + 1) k) \/
                    (chain (m + 1) k + 1 = chain m k)) /\
                  forall n : Nat, n < N + d -> Not (n = k) ->
                    chain (m + 1) n = chain m n)
    (hsingleOverlap : forall u v : Nat -> Nat,
      positive_nat_seq u ->
      positive_nat_seq v ->
      (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
      (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
      (exists t : Real,
        (negative_completion_interval d w beta gamma N u) t /\
        (negative_completion_interval d w beta gamma N v) t) ->
        exists r : Nat,
          exists chain : Nat -> Nat -> Nat,
            chain 0 = u /\
            chain r = v /\
            (forall m : Nat, m <= r ->
              positive_nat_seq (chain m) /\
              (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
            forall m : Nat, m < r ->
              exists t : Real,
                (negative_completion_interval d w beta gamma N (chain m)) t /\
                (negative_completion_interval d w beta gamma N (chain (m + 1))) t)
    (hprefixNoOverlapBridge : prefix_no_overlap_bridge_property d w beta gamma N)
    (u v : Nat -> Nat)
    (hu_pos : positive_nat_seq u)
    (hv_pos : positive_nat_seq v)
    (hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n)
    (hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n)
    (hprefix : exists k : Nat,
      k < N /\
      ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
      (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) :
    exists r : Nat,
      exists chain : Nat -> Nat -> Nat,
        chain 0 = u /\
        chain r = v /\
        (forall m : Nat, m <= r ->
          positive_nat_seq (chain m) /\
          (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
        forall m : Nat, m < r ->
          exists t : Real,
            (negative_completion_interval d w beta gamma N (chain m)) t /\
            (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  sorry_using [negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_fixed_level_core_direct_overlap_local,
    negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_fixed_level_core_no_direct_overlap_frontier_local]

@[blueprint "lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible intervals.
    Assume that
    $\sum_{n=0}^\infty \operatorname{weighted\_window}(d,w,\beta,n)^{-1}$ converges,
    that $\beta_n/\gamma_n\to0$, and that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to\infty$ as
    $n\to\infty$. Then there is $N_0\in\mathbb N$ such that, for every $N\ge N_0$ and
    every pair of positive sequences $u,v:\mathbb N\to\mathbb N$ with
    $\beta_n\le u_n\le\gamma_n$ and $\beta_n\le v_n\le\gamma_n$ for every $n$, if
    there is a coordinate $k<N$ such that $u_k$ and $v_k$ differ by one and
    $u_n=v_n$ for every $n<N+d$ with $n\ne k$, then there are $r\in\mathbb N$ and
    a chain $c:\mathbb N\to(\mathbb N\to\mathbb N)$ such that $c_0=u$, $c_r=v$, each
    $c_m$ with $m\le r$ is positive and satisfies
    $\beta_n\le c_m(n)\le\gamma_n$ for every $n$, and, for every $m<r$, the
    level-$N$ negative completion intervals attached to $c_m$ and $c_{m+1}$ intersect.
    -/)
  (proof := /-- Apply
    \cref{lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-eventual-level-data}
    to obtain a threshold after which the positive lower-tail width, the fixed-level
    finite-gap alternative, terminal bridge, completion bands, prefix no-overlap bridge
    property, and direct-overlap converter are all available. For a fixed $N\ge N_0$ and positive bounded
    prefix-adjacent pair $u,v$, pass these fixed-level inputs and the displayed
    prefix-adjacency witness to
    \cref{lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier-fixed-level-core}.
    Its conclusion is exactly the required finite positive bounded overlap chain from
    $u$ to $v$. -/)
  (title := /-- Prefix-case finite-chain frontier -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    exists N0 : Nat,
      forall N : Nat, N0 <= N ->
        forall u v : Nat -> Nat,
          positive_nat_seq u ->
          positive_nat_seq v ->
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
          (exists k : Nat,
            k < N /\
            ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
            (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
            exists r : Nat,
              exists chain : Nat -> Nat -> Nat,
                chain 0 = u /\
                chain r = v /\
                (forall m : Nat, m <= r ->
                  positive_nat_seq (chain m) /\
                  (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
                forall m : Nat, m < r ->
                  exists t : Real,
                    (negative_completion_interval d w beta gamma N (chain m)) t /\
                    (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  sorry_using [negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_eventual_level_data,
    negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier_fixed_level_core]

@[blueprint "lem:negative-full-prefix-adjacent-bridge-prefix-case"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible intervals.
    Assume that
    $\sum_{n=0}^\infty \operatorname{weighted\_window}(d,w,\beta,n)^{-1}$ converges,
    that $\beta_n/\gamma_n\to0$, and that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to\infty$ as
    $n\to\infty$. Then there is $N_0\in\mathbb N$ such that, for every $N\ge N_0$ and
    every pair of positive sequences $u,v:\mathbb N\to\mathbb N$ with
    $\beta_n\le u_n\le\gamma_n$ and $\beta_n\le v_n\le\gamma_n$ for every $n$, if
    there is a coordinate $k<N$ such that $u_k$ and $v_k$ differ by one and
    $u_n=v_n$ for every $n<N+d$ with $n\ne k$, then there are $r\in\mathbb N$ and
    a chain $c:\mathbb N\to(\mathbb N\to\mathbb N)$ such that $c_0=u$, $c_r=v$, each
    $c_m$ with $m\le r$ is positive and satisfies
    $\beta_n\le c_m(n)\le\gamma_n$ for every $n$, and, for every $m<r$, the
    level-$N$ negative completion intervals attached to $c_m$ and $c_{m+1}$ intersect.
    -/)
  (proof := /-- Apply
    \cref{lem:negative-full-prefix-adjacent-bridge-prefix-case-overlap-frontier} to
    obtain a threshold after which every prefix-adjacent positive bounded pair is joined
    by a finite positive bounded chain with consecutive level-$N$ negative completion
    intervals intersecting. For a fixed $N\ge N_0$ and pair $u,v$, the hypothesis that
    they differ by one at a prefix coordinate and agree at all other coordinates below
    $N+d$ is exactly the input required by that frontier, and its conclusion is exactly
    the asserted chain. -/)
  (title := /-- Prefix adjacent full-prefix bridge -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_prefix_case
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    exists N0 : Nat,
      forall N : Nat, N0 <= N ->
        forall u v : Nat -> Nat,
          positive_nat_seq u ->
          positive_nat_seq v ->
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
          (exists k : Nat,
            k < N /\
            ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
            (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
            exists r : Nat,
              exists chain : Nat -> Nat -> Nat,
                chain 0 = u /\
                chain r = v /\
                (forall m : Nat, m <= r ->
                  positive_nat_seq (chain m) /\
                  (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
                forall m : Nat, m < r ->
                  exists t : Real,
                    (negative_completion_interval d w beta gamma N (chain m)) t /\
                    (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  exact negative_full_prefix_adjacent_bridge_prefix_case_overlap_frontier
    (d := d) (w := w) (beta := beta) (gamma := gamma)
    hd hlast hadm hsum hsep hcond

@[blueprint "lem:negative-full-prefix-adjacent-bridge-nonterminal-case"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible intervals.
    Assume that $(\operatorname{weighted\_window}(d,w,\beta,n))^{-1}$ is summable, that
    $\beta_n/\gamma_n\to0$, and that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to\infty$. Then there
    is $N_0\in\mathbb N$ such that, for every $N\ge N_0$ and every positive sequences
    $u,v:\mathbb N\to\mathbb N$ satisfying
    $\beta_n\le u_n\le\gamma_n$ and $\beta_n\le v_n\le\gamma_n$ for every $n$, if
    there is $k<N+d$ such that not both $N\le k$ and $k+1=N+d$, the values $u_k$ and
    $v_k$ differ by one, and $u_n=v_n$ for every $n<N+d$ with $n\ne k$, then there
    are $r\in\mathbb N$ and a chain $c:\mathbb N\to(\mathbb N\to\mathbb N)$ with
    $c_0=u$ and $c_r=v$ such that every $c_m$ with $m\le r$ is positive and satisfies
    $\beta_n\le c_m(n)\le\gamma_n$ for every $n$, and the level-$N$ negative completion
    intervals attached to $c_m$ and $c_{m+1}$ intersect for every $m<r$. -/)
  (proof := /-- First apply
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-finite-gap-one} to
    obtain a threshold for fixed unit finite-gap control, and apply
    \cref{lem:negative-full-prefix-adjacent-bridge-terminal-case} to obtain a threshold
    for terminal adjacent bridges. Apply
    \cref{lem:negative-full-prefix-adjacent-bridge-prefix-case} to obtain a threshold
    for prefix-coordinate adjacent bridges. Above the maximum of these three thresholds,
    fix $N$. The fixed-level hypotheses supplied by these three threshold statements,
    together with the admissible completion-band path from
    \cref{lem:negative-admissible-completion-band-path}, the terminal-band path from
    \cref{lem:negative-terminal-completion-band-path}, and the direct-overlap converter
    \cref{lem:negative-full-prefix-single-overlap-chain-local}, are exactly the inputs
    of \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case-level}. Applying
    that fixed-level assembly lemma to the nonterminal adjacency witness gives the
    asserted chain. -/)
  (title := /-- Nonterminal adjacent full-prefix bridge -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge_nonterminal_case
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    exists N0 : Nat,
      forall N : Nat, N0 <= N ->
        forall u v : Nat -> Nat,
          positive_nat_seq u ->
          positive_nat_seq v ->
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
          (exists k : Nat,
            k < N + d /\
            Not (N <= k /\ k + 1 = N + d) /\
            ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
            (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
            exists r : Nat,
              exists chain : Nat -> Nat -> Nat,
                chain 0 = u /\
                chain r = v /\
                (forall m : Nat, m <= r ->
                  positive_nat_seq (chain m) /\
                  (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
                forall m : Nat, m < r ->
                  exists t : Real,
                    (negative_completion_interval d w beta gamma N (chain m)) t /\
                    (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  rcases negative_full_prefix_adjacent_bridge_nonterminal_case_finite_gap_one
      (d := d) (w := w) (beta := beta) (gamma := gamma)
      hd hlast hadm hsum hsep hcond with ⟨Nfinite, hfinite⟩
  rcases negative_full_prefix_adjacent_bridge_terminal_case
      (d := d) (w := w) (beta := beta) (gamma := gamma)
      hd hlast hadm hsum hsep hcond with ⟨Nterminal, hterminal⟩
  rcases negative_full_prefix_adjacent_bridge_prefix_case
      (d := d) (w := w) (beta := beta) (gamma := gamma)
      hd hlast hadm hsum hsep hcond with ⟨Nprefix, hprefix⟩
  refine ⟨max Nfinite (max Nterminal Nprefix), ?_⟩
  intro N hN u v hu_pos hv_pos hu_bounds hv_bounds hnonterminal
  have hNfinite : Nfinite <= N :=
    Nat.le_trans (Nat.le_max_left Nfinite (max Nterminal Nprefix)) hN
  have hNterminal : Nterminal <= N :=
    Nat.le_trans
      (Nat.le_trans (Nat.le_max_left Nterminal Nprefix)
        (Nat.le_max_right Nfinite (max Nterminal Nprefix))) hN
  have hNprefix : Nprefix <= N :=
    Nat.le_trans
      (Nat.le_trans (Nat.le_max_right Nterminal Nprefix)
        (Nat.le_max_right Nfinite (max Nterminal Nprefix))) hN
  exact negative_full_prefix_adjacent_bridge_nonterminal_case_level
    (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
    hadm
    (hfinite N hNfinite)
    (hterminal N hNterminal)
    (negative_admissible_completion_band_path
      (d := d) (beta := beta) (gamma := gamma) hadm N)
    (negative_terminal_completion_band_path
      (d := d) (beta := beta) (gamma := gamma) hd hadm N)
    (hprefix N hNprefix)
    (fun u v hu_pos hv_pos hu_bounds hv_bounds hoverlap =>
      negative_full_prefix_single_overlap_chain_local
        (d := d) (w := w) (beta := beta) (gamma := gamma) (N := N)
        hu_pos hv_pos hu_bounds hv_bounds hoverlap)
    u v hu_pos hv_pos hu_bounds hv_bounds hnonterminal

@[blueprint "lem:negative-full-prefix-adjacent-bridge"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible intervals.
    Assume that $(\operatorname{weighted\_window}(d,w,\beta,n))^{-1}$ is summable, that
    $\beta_n/\gamma_n\to0$, and that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to\infty$. Then there
    is $N_0\in\mathbb N$ such that, for every $N\ge N_0$ and every positive sequences
    $u,v:\mathbb N\to\mathbb N$ with $\beta_n\le u_n,v_n\le\gamma_n$ for all $n$, if
    there is $k<N+d$ such that $u_k$ and $v_k$ differ by one and $u_n=v_n$ for every
    $n<N+d$ with $n\ne k$, then there are $r\in\mathbb N$ and a chain
    $c:\mathbb N\to(\mathbb N\to\mathbb N)$ with $c_0=u$ and $c_r=v$ such that every
    $c_m$ for $m\le r$ is positive and lies between $\beta$ and $\gamma$, and the
    level-$N$ negative completion intervals attached to $c_m$ and $c_{m+1}$ intersect
    for every $m<r$. -/)
  (proof := /-- Let $N_{\mathrm t}$ be supplied by
    \cref{lem:negative-full-prefix-adjacent-bridge-terminal-case} and let
    $N_{\mathrm n}$ be supplied by
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case}. Set
    $N_0=\max\{N_{\mathrm t},N_{\mathrm n}\}$. For $N\ge N_0$ and adjacent positive
    bounded sequences $u$ and $v$, either the changed coordinate is the terminal
    coordinate satisfying $N\le k$ and $k+1=N+d$, or it is not. In the terminal case,
    \cref{lem:negative-full-prefix-adjacent-bridge-terminal-case} gives the required
    overlapping chain. In the nonterminal case, the original adjacency witness also
    satisfies the nonterminal hypothesis, so
    \cref{lem:negative-full-prefix-adjacent-bridge-nonterminal-case} gives the required
    overlapping chain. -/)
  (title := /-- Adjacent full-prefix moves admit overlapping suffix chains -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_adjacent_bridge
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    exists N0 : Nat,
      forall N : Nat, N0 <= N ->
        forall u v : Nat -> Nat,
          positive_nat_seq u ->
          positive_nat_seq v ->
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
          (exists k : Nat,
            k < N + d /\
            ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
            (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
            exists r : Nat,
              exists chain : Nat -> Nat -> Nat,
                chain 0 = u /\
                chain r = v /\
                (forall m : Nat, m <= r ->
                  positive_nat_seq (chain m) /\
                  (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
                forall m : Nat, m < r ->
                  exists t : Real,
                    (negative_completion_interval d w beta gamma N (chain m)) t /\
                    (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
  rcases negative_full_prefix_adjacent_bridge_terminal_case (d := d) (w := w)
      (beta := beta) (gamma := gamma) hd hlast hadm hsum hsep hcond with ⟨Nt, ht⟩
  rcases negative_full_prefix_adjacent_bridge_nonterminal_case (d := d) (w := w)
      (beta := beta) (gamma := gamma) hd hlast hadm hsum hsep hcond with ⟨Nn, hn⟩
  refine ⟨max Nt Nn, ?_⟩
  intro N hN u v hu_pos hv_pos hu_bounds hv_bounds hadj
  have hNt : Nt <= N := Nat.le_trans (Nat.le_max_left Nt Nn) hN
  have hNn : Nn <= N := Nat.le_trans (Nat.le_max_right Nt Nn) hN
  by_cases hterm : exists k : Nat,
      N <= k /\
      k + 1 = N + d /\
      ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
      (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)
  · exact ht N hNt u v hu_pos hv_pos hu_bounds hv_bounds hterm
  · apply hn N hNn u v hu_pos hv_pos hu_bounds hv_bounds
    rcases hadj with ⟨k, hklt, hdiff, hagree⟩
    refine ⟨k, hklt, ?_, hdiff, hagree⟩
    intro hkterm
    exact hterm ⟨k, hkterm.1, hkterm.2, hdiff, hagree⟩

@[blueprint "lem:negative-full-prefix-positive-of-lower-bound"
  (statement := /-- Let $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible interval
    data. If a sequence $a:\mathbb N\to\mathbb N$ satisfies $\beta_n\le a_n\le\gamma_n$
    for every $n$, then $a$ is a positive integer sequence. -/)
  (proof := /-- By \cref{def:interval-admissible}, the lower endpoint $\beta$ is a
    positive integer sequence. Since $\beta_n\le a_n$ for every $n$, each term $a_n$ is
    positive, which is exactly \cref{def:positive-nat-seq}. -/)
  (title := /-- Positivity from a lower admissible bound -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_positive_of_lower_bound
    {beta gamma a : Nat -> Nat}
    (hadm : interval_admissible beta gamma)
    (ha_bounds : forall n : Nat, beta n <= a n /\ a n <= gamma n) :
    positive_nat_seq a := by
  intro n
  exact lt_of_lt_of_le (hadm.1 n) (ha_bounds n).1

@[blueprint "lem:negative-full-prefix-endpoint-gap-frontier"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible interval
    data. Assume that the reciprocal weighted windows $1/W_n(\beta)$ are summable, that
    $\beta_n/\gamma_n\to0$, and that the negative-condition term attached to
    $(d,w,\beta,\gamma)$ tends to infinity. Then there are $\rho>0$ and
    $N_0\in\mathbb N$ such that, for every $N\ge N_0$, there are sequences
    $u,v:\mathbb N\to\mathbb N$ satisfying $\beta_n\le u_n\le\gamma_n$ and
    $\beta_n\le v_n\le\gamma_n$ for every $n$, satisfying $u_n=v_n=\beta_n$ for every
    $n\ge N+d$, and obeying
    \[
      \sum_{n=0}^{N}\frac{1}{W_n(u)}+\rho
      \le \sum_{n=0}^{N}\frac{1}{W_n(v)}+T_N(\beta),
    \]
    where $T_N(\beta)=\sum_{m=0}^{\infty}1/W_{N+1+m}(\beta)$ is the all-ones weighted
    tail. -/)
  (proof := /-- By the convergence $\beta_n/\gamma_n\to0$, choose $N_0$ so that
    $\beta_k/\gamma_k<1$ at $k=N_0+d-1$. The positivity clauses in
    \cref{def:interval-admissible} give positive denominators, so this inequality implies
    $\beta_k<\gamma_k$. Let $j_*$ be the last element of $\operatorname{Fin}(d)$. By
    \cref{def:last-weight-positive}, $w_{j_*}>0$; hence, after replacing only the
    coordinate $k$ of $\beta$ by $\gamma_k$, the weighted window at level $N_0$ is
    strictly larger than the lower weighted window, while all lower weighted windows are
    bounded above by the corresponding modified windows by \cref{def:weighted-window}.
    Thus the reciprocal window at $N_0$ decreases by a positive amount $\Delta$.

    Set $u$ to be this one-coordinate modification of $\beta$, set $v=\beta$, and take
    $\rho=\Delta/2$. The bounds $\beta_n\le u_n,v_n\le\gamma_n$ follow from
    \cref{def:interval-admissible}; for every $N\ge N_0$, the changed coordinate is below
    $N+d$, so both $u$ and $v$ agree with $\beta$ on all coordinates $n\ge N+d$. In the
    finite sums through $N$, every reciprocal $u$-window is at most the corresponding
    reciprocal $\beta$-window, and the term at $N_0$ is smaller by $\Delta$. The all-ones
    tail in \cref{def:weighted-tail} is non-negative, so adding it to the right-hand side
    gives the asserted inequality with the positive constant $\rho$. -/)
  (title := /-- Frontier endpoint-gap witnesses for full prefixes -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_endpoint_gap_frontier
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    exists rho : Real, 0 < rho /\
      exists N0 : Nat,
        forall N : Nat, N0 <= N ->
          exists u v : Nat -> Nat,
            (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
            (forall n : Nat, beta n <= v n /\ v n <= gamma n) /\
            (forall n : Nat, N + d <= n -> u n = beta n) /\
            (forall n : Nat, N + d <= n -> v n = beta n) /\
            (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) + rho <=
              (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n) +
                weighted_tail d w beta (fun _ : Nat => 1) N := by
  classical
  have hbeta_pos : positive_nat_seq beta := hadm.1
  have hgamma_pos : positive_nat_seq gamma := hadm.2.1
  have hbeta_le_gamma : forall n : Nat, beta n <= gamma n := hadm.2.2.2.2
  have hsmall_eventually :
      ∀ᶠ n : Nat in Filter.atTop,
        ‖(beta n : Real) / (gamma n : Real)‖ < 1 :=
    (NormedAddCommGroup.tendsto_nhds_zero.mp hsep) 1 zero_lt_one
  rcases Filter.eventually_atTop.1 hsmall_eventually with ⟨N0, hN0_small⟩
  let k : Nat := N0 + d - 1
  let jlast : Fin d := ⟨d - 1, by omega⟩
  have hjlast_eq : jlast.val + 1 = d := by
    dsimp [jlast]
    omega
  have hjlast_index : N0 + jlast.val = k := by
    dsimp [jlast, k]
    omega
  have hN0_le_k : N0 <= k := by
    dsimp [k]
    omega
  have hratio_norm : ‖(beta k : Real) / (gamma k : Real)‖ < 1 :=
    hN0_small k hN0_le_k
  have hratio_nonneg : 0 <= (beta k : Real) / (gamma k : Real) := by
    exact div_nonneg (by positivity) (by positivity)
  have hratio_lt_one : (beta k : Real) / (gamma k : Real) < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hratio_nonneg] using hratio_norm
  have hgamma_k_pos : 0 < (gamma k : Real) := by
    exact_mod_cast hgamma_pos k
  have hbeta_lt_gamma_real : (beta k : Real) < (gamma k : Real) := by
    have hmul := mul_lt_mul_of_pos_right hratio_lt_one hgamma_k_pos
    have hcancel : ((beta k : Real) / (gamma k : Real)) * (gamma k : Real) =
        (beta k : Real) := by
      field_simp [hgamma_k_pos.ne']
    simpa [hcancel] using hmul
  have hbeta_lt_gamma : beta k < gamma k := by
    exact_mod_cast hbeta_lt_gamma_real
  let u : Nat -> Nat := fun n : Nat => if n = k then gamma k else beta n
  let v : Nat -> Nat := beta
  have hu_bounds : forall n : Nat, beta n <= u n /\ u n <= gamma n := by
    intro n
    by_cases hn : n = k
    · subst n
      simp [u, hbeta_le_gamma]
    · simp [u, hn, hbeta_le_gamma]
  have hv_bounds : forall n : Nat, beta n <= v n /\ v n <= gamma n := by
    intro n
    simp [v, hbeta_le_gamma]
  have hu_pos : positive_nat_seq u := by
    intro n
    exact lt_of_lt_of_le (hbeta_pos n) (hu_bounds n).1
  have hwin_beta_pos : forall n : Nat, 0 < weighted_window d w beta n := by
    intro n
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    have hpos : 0 < (beta (n + j.val) : Real) := by
      exact_mod_cast hbeta_pos (n + j.val)
    exact pow_pos hpos (w j)
  have hwin_u_pos : forall n : Nat, 0 < weighted_window d w u n := by
    intro n
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    have hpos : 0 < (u (n + j.val) : Real) := by
      exact_mod_cast hu_pos (n + j.val)
    exact pow_pos hpos (w j)
  have hwin_beta_le_u : forall n : Nat,
      weighted_window d w beta n <= weighted_window d w u n := by
    intro n
    unfold weighted_window
    refine Finset.prod_le_prod ?_ ?_
    · intro j hj
      exact pow_nonneg (by positivity : 0 <= (beta (n + j.val) : Real)) (w j)
    · intro j hj
      have hnonneg : 0 <= (beta (n + j.val) : Real) := by positivity
      have hle : (beta (n + j.val) : Real) <= (u (n + j.val) : Real) := by
        exact_mod_cast (hu_bounds (n + j.val)).1
      exact pow_le_pow_left₀ hnonneg hle (w j)
  have hterm_le : forall n : Nat,
      (1 : Real) / weighted_window d w u n <=
        (1 : Real) / weighted_window d w beta n := by
    intro n
    rw [one_div, one_div]
    exact (inv_le_inv₀ (hwin_u_pos n) (hwin_beta_pos n)).2 (hwin_beta_le_u n)
  let B : Real := ∏ j ∈ (Finset.univ.erase jlast),
      (beta (N0 + j.val) : Real) ^ (w j)
  have hB_pos : 0 < B := by
    dsimp [B]
    refine Finset.prod_pos ?_
    intro j hj
    have hpos : 0 < (beta (N0 + j.val) : Real) := by
      exact_mod_cast hbeta_pos (N0 + j.val)
    exact pow_pos hpos (w j)
  have hbeta_factor :
      weighted_window d w beta N0 = B * (beta k : Real) ^ (w jlast) := by
    dsimp [B]
    unfold weighted_window
    have hprod :=
      (Finset.prod_erase_mul (s := (Finset.univ : Finset (Fin d)))
        (f := fun j : Fin d => (beta (N0 + j.val) : Real) ^ (w j))
        (a := jlast) (Finset.mem_univ jlast)).symm
    simpa [hjlast_index] using hprod
  have herase_u_eq :
      (∏ j ∈ (Finset.univ.erase jlast), (u (N0 + j.val) : Real) ^ (w j)) = B := by
    dsimp [B]
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hj_ne : j ≠ jlast := (Finset.mem_erase.mp hj).1
    have hidx_ne : N0 + j.val ≠ k := by
      intro hidx
      apply hj_ne
      ext
      dsimp [jlast, k] at hidx ⊢
      omega
    simp [u, hidx_ne]
  have hu_jlast : u (N0 + jlast.val) = gamma k := by
    simp [u, hjlast_index]
  have hu_factor :
      weighted_window d w u N0 = B * (gamma k : Real) ^ (w jlast) := by
    unfold weighted_window
    have hprod :=
      (Finset.prod_erase_mul (s := (Finset.univ : Finset (Fin d)))
        (f := fun j : Fin d => (u (N0 + j.val) : Real) ^ (w j))
        (a := jlast) (Finset.mem_univ jlast)).symm
    simpa [herase_u_eq, hu_jlast] using hprod
  have hwlast_pos : 0 < w jlast := by
    exact lt_of_lt_of_le zero_lt_one (hlast jlast hjlast_eq)
  have hpow_lt : (beta k : Real) ^ (w jlast) < (gamma k : Real) ^ (w jlast) := by
    exact pow_lt_pow_left₀ hbeta_lt_gamma_real
      (by positivity : 0 <= (beta k : Real)) (Nat.ne_of_gt hwlast_pos)
  have hwin_strict : weighted_window d w beta N0 < weighted_window d w u N0 := by
    rw [hbeta_factor, hu_factor]
    exact mul_lt_mul_of_pos_left hpow_lt hB_pos
  have hterm_strict :
      (1 : Real) / weighted_window d w u N0 <
        (1 : Real) / weighted_window d w beta N0 := by
    rw [one_div, one_div]
    exact (inv_lt_inv₀ (hwin_u_pos N0) (hwin_beta_pos N0)).2 hwin_strict
  let gap : Real :=
    (1 : Real) / weighted_window d w beta N0 -
      (1 : Real) / weighted_window d w u N0
  let rho : Real := gap / 2
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    exact sub_pos.mpr hterm_strict
  have hrho : 0 < rho := by
    dsimp [rho]
    linarith
  refine ⟨rho, hrho, N0, ?_⟩
  intro N hN
  refine ⟨u, v, hu_bounds, hv_bounds, ?_, ?_, ?_⟩
  · intro n hn
    have hnk : n ≠ k := by
      dsimp [k] at hn ⊢
      omega
    simp [u, hnk]
  · intro n hn
    simp [v]
  · let termu : Nat -> Real := fun n : Nat =>
        (1 : Real) / weighted_window d w u n
    let termb : Nat -> Real := fun n : Nat =>
        (1 : Real) / weighted_window d w beta n
    have hN0_mem : N0 ∈ Finset.range (N + 1) := by
      simp [Finset.mem_range]
      omega
    have hsum_erase_le :
        (∑ n ∈ (Finset.range (N + 1)).erase N0, termu n) <=
          ∑ n ∈ (Finset.range (N + 1)).erase N0, termb n := by
      refine Finset.sum_le_sum ?_
      intro n hn
      exact hterm_le n
    have hsum_u_decomp :
        (∑ n ∈ Finset.range (N + 1), termu n) =
          (∑ n ∈ (Finset.range (N + 1)).erase N0, termu n) + termu N0 := by
      exact (Finset.sum_erase_add (s := Finset.range (N + 1))
        (f := termu) hN0_mem).symm
    have hsum_beta_decomp :
        (∑ n ∈ Finset.range (N + 1), termb n) =
          (∑ n ∈ (Finset.range (N + 1)).erase N0, termb n) + termb N0 := by
      exact (Finset.sum_erase_add (s := Finset.range (N + 1))
        (f := termb) hN0_mem).symm
    have hsum_gap :
        (∑ n ∈ Finset.range (N + 1), termu n) + gap <=
          ∑ n ∈ Finset.range (N + 1), termb n := by
      rw [hsum_u_decomp, hsum_beta_decomp]
      dsimp [termu, termb, gap]
      linarith
    have hrho_le_gap : rho <= gap := by
      dsimp [rho]
      linarith
    have htail_nonneg : 0 <= weighted_tail d w beta (fun _ : Nat => 1) N := by
      rw [weighted_tail]
      refine tsum_nonneg ?_
      intro m
      exact div_nonneg (by positivity) (le_of_lt (hwin_beta_pos (N + 1 + m)))
    calc
      (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) + rho
          <= (∑ n ∈ Finset.range (N + 1), termu n) + gap := by
            dsimp [termu]
            linarith
      _ <= ∑ n ∈ Finset.range (N + 1), termb n := hsum_gap
      _ <= (∑ n ∈ Finset.range (N + 1), termb n) +
            weighted_tail d w beta (fun _ : Nat => 1) N := by
            exact le_add_of_nonneg_right htail_nonneg
      _ = (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n) +
            weighted_tail d w beta (fun _ : Nat => 1) N := by
            simp [termb, v]

@[blueprint "lem:negative-full-prefix-endpoint-span-lower-bound"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible interval
    data. Assume that the reciprocal weighted windows formed from $\beta$ are summable,
    that $\beta_n/\gamma_n\to0$, and that the negative-condition term tends to infinity.
    Then there are $\rho>0$ and $N_0$ such that, for every $N\ge N_0$, there are positive
    sequences $u,v:\mathbb N\to\mathbb N$ with $\beta_n\le u_n,v_n\le\gamma_n$ for every
    $n$ and with $u_n=v_n=\beta_n$ for every $n\ge N+d$, such that
    \[
      \sum_{n=0}^{N}\frac{1}{W_n(u)}+\rho
      \le \sum_{n=0}^{N}\frac{1}{W_n(v)}+T_N(\beta),
    \]
    where $W_n(\cdot)$ is the weighted window and $T_N(\beta)$ is the all-ones weighted
    tail formed from $\beta$. -/)
  (proof := /-- Apply \cref{lem:negative-full-prefix-endpoint-gap-frontier} to obtain
    $\rho>0$, a threshold $N_0$, and, for each $N\ge N_0$, endpoint witnesses $u$ and
    $v$ with the required coordinatewise bounds, suffix identities, and endpoint
    inequality. Then \cref{lem:negative-full-prefix-positive-of-lower-bound} converts the
    lower bounds $\beta_n\le u_n$ and $\beta_n\le v_n$, together with
    \cref{def:interval-admissible}, into the two required
    \cref{def:positive-nat-seq} hypotheses. Combining these facts gives exactly the
    asserted endpoint span. -/)
  (title := /-- Eventual lower bound for full-prefix endpoint spans -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_endpoint_span_lower_bound
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    exists rho : Real, 0 < rho /\
      exists N0 : Nat,
        forall N : Nat, N0 <= N ->
          exists u v : Nat -> Nat,
            positive_nat_seq u /\
            positive_nat_seq v /\
            (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
            (forall n : Nat, beta n <= v n /\ v n <= gamma n) /\
            (forall n : Nat, N + d <= n -> u n = beta n) /\
            (forall n : Nat, N + d <= n -> v n = beta n) /\
            (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) + rho <=
              (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n) +
                weighted_tail d w beta (fun _ : Nat => 1) N := by
  rcases negative_full_prefix_endpoint_gap_frontier (d := d) (w := w) (beta := beta)
      (gamma := gamma) hd hlast hadm hsum hsep hcond with ⟨rho, hrho, N0, hN0⟩
  refine ⟨rho, hrho, N0, ?_⟩
  intro N hN
  rcases hN0 N hN with ⟨u, v, hu_bounds, hv_bounds, hu_suffix, hv_suffix, hineq⟩
  refine ⟨u, v, ?_, ?_, hu_bounds, hv_bounds, hu_suffix, hv_suffix, hineq⟩
  · exact negative_full_prefix_positive_of_lower_bound (beta := beta) (gamma := gamma)
      (a := u) hadm hu_bounds
  · exact negative_full_prefix_positive_of_lower_bound (beta := beta) (gamma := gamma)
      (a := v) hadm hv_bounds

@[blueprint "lem:negative-finite-initial-width-minimum"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible interval
    data. Assume that the reciprocal weighted windows formed from $\beta$ are summable.
    Then, for every cutoff $N_0$, there is a number $\rho>0$ such that for every
    $N<N_0$ there are real numbers $x$ and $y$ with $x+\rho\le y$, and every point
    $z\in[x,y]$ lies in the level-$N$ negative completion interval attached to some
    positive sequence $a$ satisfying $\beta_n\le a_n\le\gamma_n$ for all $n$. -/)
  (proof := /-- By \cref{def:interval-admissible}, the sequence $\beta$ is positive and
    satisfies $\beta_n\le\gamma_n$ for every $n$. Therefore every lower weighted window
    in \cref{def:weighted-window} is positive, so the first reciprocal lower-window term
    after a level $N$ is positive. By
    \cref{lem:negative-lower-tail-first-term-le}, this first term is bounded above by
    the all-ones lower tail in \cref{def:weighted-tail}. If $0<\rho$ is bounded above by
    that tail, choose $x$ to be the finite lower partial sum through $N$ and choose
    $y=x+T_N$, where $T_N$ is the same tail. Then
    \cref{def:negative-completion-interval} identifies $[x,y]$ with the
    completion interval attached to $a=\beta$, and this sequence is positive and lies
    between $\beta$ and $\gamma$.

    It remains to choose $\rho$ uniformly below a finite cutoff. Induct on $N_0$. For
    $N_0=0$, any positive $\rho$ works. In the successor step, let $\rho_0$ be the width
    for all levels $N<N_0$, let $\tau$ be the first reciprocal lower-window term after
    level $N_0$, and set $\rho=\min\{\rho_0,\tau\}$. The old intervals still have width
    at least $\rho$, and the new level $N_0$ is handled by the interval attached to
    $a=\beta$ because $\tau$ is at most its lower tail. -/)
  (title := /-- Minimum width for finitely many initial levels -/)
  (latexEnv := "lemma")]
lemma negative_finite_initial_width_minimum
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n))) :
    forall N0 : Nat,
      exists rho : Real, 0 < rho /\
        forall N : Nat, N < N0 ->
          exists x y : Real,
            x + rho <= y /\
            (forall z : Real,
              Set.Icc x y z ->
                exists a : Nat -> Nat,
                  positive_nat_seq a /\
                  (forall n : Nat, beta n <= a n /\ a n <= gamma n) /\
                  (negative_completion_interval d w beta gamma N a) z) := by
  classical
  have hbeta_pos : positive_nat_seq beta := hadm.1
  have hbeta_le_gamma : ∀ n : ℕ, beta n ≤ gamma n := hadm.2.2.2.2
  have hsum' : Summable (fun n : ℕ => (weighted_window d w beta n)⁻¹) := by
    simpa using hsum
  have hwin_pos : ∀ n : ℕ, 0 < weighted_window d w beta n := by
    intro n
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    have hpos : 0 < (beta (n + j.val) : ℝ) := by
      exact_mod_cast hbeta_pos (n + j.val)
    exact pow_pos hpos (w j)
  have hfirst_pos : ∀ N : ℕ, 0 < (1 : ℝ) / weighted_window d w beta (N + 1) := by
    intro N
    exact div_pos zero_lt_one (hwin_pos (N + 1))
  have hfirst_le_tail : ∀ N : ℕ,
      (1 : ℝ) / weighted_window d w beta (N + 1) ≤
        weighted_tail d w beta (fun _ : ℕ => 1) N :=
    negative_lower_tail_first_term_le hbeta_pos hsum'
  have hlevel : ∀ N : ℕ, ∀ rho : ℝ, 0 < rho →
      rho ≤ weighted_tail d w beta (fun _ : ℕ => 1) N →
        ∃ x y : ℝ,
          x + rho ≤ y ∧
          (∀ z : ℝ,
            Set.Icc x y z →
              ∃ a : ℕ → ℕ,
                positive_nat_seq a ∧
                (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
                (negative_completion_interval d w beta gamma N a) z) := by
    intro N rho hrho hrho_tail
    let x : ℝ := ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w beta n
    let y : ℝ := x + weighted_tail d w beta (fun _ : ℕ => 1) N
    refine ⟨x, y, ?_, ?_⟩
    · dsimp [y]
      linarith
    · intro z hz
      refine ⟨beta, hbeta_pos, ?_, ?_⟩
      · intro n
        exact ⟨le_rfl, hbeta_le_gamma n⟩
      · simpa [negative_completion_interval, x, y] using hz
  intro N0
  induction N0 with
  | zero =>
      refine ⟨1, by norm_num, ?_⟩
      intro N hN
      omega
  | succ N0 ih =>
      rcases ih with ⟨rho0, hrho0, hih⟩
      let tau : ℝ := (1 : ℝ) / weighted_window d w beta (N0 + 1)
      let rho : ℝ := min rho0 tau
      have hrho : 0 < rho := by
        exact lt_min hrho0 (by simpa [tau] using hfirst_pos N0)
      refine ⟨rho, hrho, ?_⟩
      intro N hN
      by_cases hlt : N < N0
      · rcases hih N hlt with ⟨x, y, hxy, hmem⟩
        refine ⟨x, y, ?_, hmem⟩
        have hrho_le : rho ≤ rho0 := by
          exact min_le_left rho0 tau
        linarith
      · have hN_eq : N = N0 := by
          omega
        subst N
        have hrho_tail : rho ≤ weighted_tail d w beta (fun _ : ℕ => 1) N0 := by
          exact (min_le_right rho0 tau).trans (by simpa [tau] using hfirst_le_tail N0)
        exact hlevel N0 rho hrho hrho_tail

@[blueprint "lem:negative-completion-interval-eq-of-agree-prefix"
  (statement := /-- If two auxiliary sequences agree below $N+d$, then their level-$N$
    negative completion intervals are equal. -/)
  (proof := /-- For each $n\le N$, the weighted window beginning at $n$ uses only
    coordinates below $N+d$, so \cref{lem:negative-window-eq-of-agree-below} identifies
    the corresponding weighted windows. Summing the reciprocals gives equal finite left
    endpoints, and unfolding \cref{def:negative-completion-interval} shows that the two
    closed intervals are identical. -/)
  (title := /-- Completion intervals depend only on the relevant prefix -/)
  (latexEnv := "lemma")]
lemma negative_completion_interval_eq_of_agree_prefix
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    {N : Nat} {u v : Nat -> Nat}
    (hagree : forall n : Nat, n < N + d -> u n = v n) :
    negative_completion_interval d w beta gamma N u =
      negative_completion_interval d w beta gamma N v := by
  have hwin : forall n : Nat, n ∈ Finset.range (N + 1) ->
      weighted_window d w u n = weighted_window d w v n := by
    intro n hn
    have hnlt : n < N + 1 := by
      simpa [Finset.mem_range] using hn
    have hnle : n + d <= N + d := by
      omega
    exact negative_window_eq_of_agree_below (d := d) (w := w) (u := u) (v := v)
      (N := N + d) (n := n) hagree hnle
  have hsum :
      (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) =
        (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n) := by
    refine Finset.sum_congr rfl ?_
    intro n hn
    rw [hwin n hn]
  unfold negative_completion_interval
  rw [hsum]

@[blueprint "lem:negative-full-prefix-partial-sum-eq-of-agree-prefix"
  (statement := /-- Let two sequences $u,v:\mathbb N\to\mathbb N$ agree at every
    coordinate below $N+d$. Then their level-$N$ finite weighted reciprocal sums are
    equal. -/)
  (proof := /-- The same prefix agreement gives equality of the two level-$N$ completion
    intervals by \cref{lem:negative-completion-interval-eq-of-agree-prefix}. For the
    finite sums themselves, fix $n<N+1$; then $n+d\le N+d$, so the weighted window
    beginning at $n$ uses only coordinates below $N+d$. Hence
    \cref{lem:negative-window-eq-of-agree-below} identifies the corresponding weighted
    windows for $u$ and $v$. Summing these equal reciprocal terms over
    $\{0,\ldots,N\}$ gives the asserted equality. -/)
  (title := /-- Prefix agreement identifies finite reciprocal sums -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_partial_sum_eq_of_agree_prefix
    {d : Nat} {w : Fin d -> Nat} {N : Nat} {u v : Nat -> Nat}
    (hagree : forall n : Nat, n < N + d -> u n = v n) :
    (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w u n) =
      (∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w v n) := by
  have hcompletion_eq :
      forall beta gamma : Nat -> Nat,
        negative_completion_interval d w beta gamma N u =
          negative_completion_interval d w beta gamma N v := by
    intro beta gamma
    exact negative_completion_interval_eq_of_agree_prefix (d := d) (w := w)
      (beta := beta) (gamma := gamma) (N := N) (u := u) (v := v) hagree
  refine Finset.sum_congr rfl ?_
  intro n hn
  have hnle : n + d <= N + d := by
    have hnlt : n < N + 1 := by
      simpa [Finset.mem_range] using hn
    omega
  have hwin : weighted_window d w u n = weighted_window d w v n :=
    negative_window_eq_of_agree_below (d := d) (w := w) (u := u) (v := v)
      (N := N + d) (n := n) hagree hnle
  rw [hwin]

@[blueprint "lem:negative-full-prefix-weighted-tail-nonneg"
  (statement := /-- If $\beta,\gamma:\mathbb N\to\mathbb N$ are interval-admissible,
    then the all-ones weighted tail formed from $\beta$ is non-negative at every level
    $N$. -/)
  (proof := /-- By \cref{def:interval-admissible}, every value of $\beta$ is positive.
    Therefore every factor in each \cref{def:weighted-window} is positive, so every
    weighted window formed from $\beta$ is positive. After unfolding
    \cref{def:weighted-tail}, each summand is a quotient of $1$ by a positive weighted
    window, hence is non-negative, and the infinite sum of non-negative real terms is
    non-negative. -/)
  (title := /-- Non-negativity of the lower weighted tail -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_weighted_tail_nonneg
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hadm : interval_admissible beta gamma) (N : Nat) :
    0 <= weighted_tail d w beta (fun _ : Nat => 1) N := by
  rw [weighted_tail]
  have hbeta_pos : positive_nat_seq beta := hadm.1
  have hwin_beta_pos : forall n : Nat, 0 < weighted_window d w beta n := by
    intro n
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    have hpos : 0 < (beta (n + j.val) : Real) := by
      exact_mod_cast hbeta_pos (n + j.val)
    exact pow_pos hpos (w j)
  exact tsum_nonneg (fun m : Nat => by
    exact div_nonneg (by norm_num) (le_of_lt (hwin_beta_pos (N + 1 + m))))

@[blueprint "lem:negative-full-prefix-finite-overlap-chain-covers"
  (statement := /-- Let $I_m=[L_m,R_m]$ be a finite chain of nonempty closed real
    intervals indexed by $0\le m\le r$. If every consecutive pair intersects, then every
    point of $[L_0,R_r]$ belongs to one of the intervals $I_m$ with $m\le r$. -/)
  (proof := /-- First record the controlled-interval consequence of the hypotheses from
    \cref{lem:negative-finite-overlap-chain-contains-interval}: whenever
    $\rho>0$ and $L_0+\rho\le R_r$, the union of the chain contains a closed interval of
    length at least $\rho$. For the stated pointwise coverage, prove by induction on
    $n\le r$ that every $z$ with $L_0\le z\le R_n$ lies in some $I_m$ with $m\le n$.
    The assertion is immediate for $n=0$. For the step from $n$ to $n+1$, if
    $z\le R_n$, the induction hypothesis applies. If $R_n<z$, choose a point
    $t\in I_n\cap I_{n+1}$. Since $L_{n+1}\le t\le R_n<z$ and $z\le R_{n+1}$, the
    point $z$ belongs to $I_{n+1}$. Taking $n=r$ gives the result. -/)
  (title := /-- Coverage by a finite overlapping interval chain -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_finite_overlap_chain_covers :
    forall (r : Nat) (left right : Nat -> Real),
      (forall m : Nat, m <= r -> left m <= right m) ->
      (forall m : Nat, m < r ->
        exists t : Real,
          Set.Icc (left m) (right m) t /\
          Set.Icc (left (m + 1)) (right (m + 1)) t) ->
      forall z : Real, left 0 <= z -> z <= right r ->
        exists m : Nat, m <= r /\ Set.Icc (left m) (right m) z := by
  intro r left right hnonempty hoverlap
  have hcontrolled_interval :
      forall rho : Real, 0 < rho -> left 0 + rho <= right r ->
        exists x y : Real,
          x + rho <= y /\
          (forall z : Real,
            Set.Icc x y z ->
              exists m : Nat, m <= r /\ Set.Icc (left m) (right m) z) := by
    intro rho hrho hspan
    exact negative_finite_overlap_chain_contains_interval r left right rho hrho hnonempty
      hoverlap hspan
  have hcover :
      forall n : Nat, n <= r ->
        forall z : Real, left 0 <= z -> z <= right n ->
          exists m : Nat, m <= n /\ Set.Icc (left m) (right m) z := by
    intro n
    induction n with
    | zero =>
        intro hn z hzleft hzright
        exact ⟨0, le_rfl, hzleft, hzright⟩
    | succ n ih =>
        intro hn z hzleft hzright
        by_cases hz : z <= right n
        · rcases ih (Nat.le_trans (Nat.le_succ n) hn) z hzleft hz with ⟨m, hm, hmem⟩
          exact ⟨m, Nat.le_trans hm (Nat.le_succ n), hmem⟩
        · have hnr : n < r := Nat.lt_of_succ_le hn
          rcases hoverlap n hnr with ⟨t, ht, ht_succ⟩
          have hright_lt : right n < z := lt_of_not_ge hz
          have hleft_succ : left (n + 1) <= z :=
            le_trans ht_succ.1 (le_trans ht.2 (le_of_lt hright_lt))
          exact ⟨n + 1, le_rfl, hleft_succ, hzright⟩
  intro z hzleft hzright
  exact hcover r le_rfl z hzleft hzright

@[blueprint "lem:negative-full-prefix-large-level-interval"
  (statement := /-- Let $d\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    and let $\beta,\gamma:\mathbb N\to\mathbb N$ be interval-admissible. Let
    $\rho_\infty>0$ and let $N\ge N_\infty$ and $N\ge N_{\mathrm b}$. Suppose that, for
    every $M\ge N_\infty$, there are positive sequences $u,v:\mathbb N\to\mathbb N$
    satisfying $\beta_n\le u_n,v_n\le\gamma_n$ for all $n$, satisfying
    $u_n=v_n=\beta_n$ for every $n\ge M+d$, and satisfying
    \[
      \sum_{n<M+1}\frac{1}{\operatorname{weighted\_window}(d,w,u,n)}+
        \rho_\infty
      \le
      \sum_{n<M+1}\frac{1}{\operatorname{weighted\_window}(d,w,v,n)}+
        \operatorname{weighted\_tail}(d,w,\beta,1,M).
    \]
    Suppose also that, for every $M\ge N_{\mathrm b}$ and every pair of positive
    sequences $u,v$ satisfying $\beta_n\le u_n,v_n\le\gamma_n$ for all $n$, if the
    prefixes below $M+d$ differ by one in exactly one coordinate, then $u$ and $v$ are
    joined by a finite chain of positive bounded sequences whose consecutive level-$M$
    negative completion intervals intersect. Then there are real numbers $x,y$ with
    $x+\rho_\infty\le y$ such that every $z\in[x,y]$ belongs to the level-$N$ negative
    completion interval of some positive sequence $a$ satisfying
    $\beta_n\le a_n\le\gamma_n$ for every $n$. -/)
  (proof := /-- Choose the endpoint witnesses supplied by the endpoint-span hypothesis at
    the fixed level $N$. By \cref{lem:negative-admissible-prefix-grid-path}, represent
    their prefixes by two points of the admissible finite grid and connect these grid
    points by one-coordinate moves. Let $L(a)$ be the level-$N$ finite reciprocal sum
    attached to a sequence $a$, and let $T$ be the common lower tail. The prefix-sum
    identity \cref{lem:negative-full-prefix-partial-sum-eq-of-agree-prefix} transfers
    the endpoint-span inequality to the two grid endpoints, and
    \cref{lem:negative-full-prefix-weighted-tail-nonneg} shows that every interval
    $[L(a),L(a)+T]$ is nonempty. Prove by induction along the grid path that every point
    between the first left endpoint and the current right endpoint lies in the completion
    interval of some positive bounded sequence. At an adjacent step, points already below
    the previous right endpoint are covered by the induction hypothesis; the remaining
    points are covered by applying the bridge hypothesis and
    \cref{lem:negative-full-prefix-finite-overlap-chain-covers} to the finite overlapping
    chain supplied for that adjacent move. At the final grid point, the transferred span
    gives $L(a_0)+\rho_\infty\le L(a_r)+T$, so the interval
    $[L(a_0),L(a_0)+\rho_\infty]$ has the required length and is contained in the
    attainable union. -/)
  (title := /-- Large-level interval from full-prefix bridge chains -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_large_level_interval
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hadm : interval_admissible beta gamma)
    {rhoInf : Real} (hrhoInf : 0 < rhoInf)
    {Ninf Nb N : Nat}
    (hNinf : Ninf <= N)
    (hNb : Nb <= N)
    (hendpoint :
      forall M : Nat, Ninf <= M ->
        exists u v : Nat -> Nat,
          positive_nat_seq u /\
          positive_nat_seq v /\
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) /\
          (forall n : Nat, M + d <= n -> u n = beta n) /\
          (forall n : Nat, M + d <= n -> v n = beta n) /\
          (∑ n ∈ Finset.range (M + 1), (1 : Real) / weighted_window d w u n) + rhoInf <=
            (∑ n ∈ Finset.range (M + 1), (1 : Real) / weighted_window d w v n) +
              weighted_tail d w beta (fun _ : Nat => 1) M)
    (hbridge :
      forall M : Nat, Nb <= M ->
        forall u v : Nat -> Nat,
          positive_nat_seq u ->
          positive_nat_seq v ->
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
          (exists k : Nat,
            k < M + d /\
            ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
            (forall n : Nat, n < M + d -> Not (n = k) -> u n = v n)) ->
            exists r : Nat,
              exists chain : Nat -> Nat -> Nat,
                chain 0 = u /\
                chain r = v /\
                (forall m : Nat, m <= r ->
                  positive_nat_seq (chain m) /\
                  (forall n : Nat, beta n <= chain m n /\ chain m n <= gamma n)) /\
                forall m : Nat, m < r ->
                  exists t : Real,
                    (negative_completion_interval d w beta gamma M (chain m)) t /\
                    (negative_completion_interval d w beta gamma M (chain (m + 1))) t) :
    exists x y : Real,
      x + rhoInf <= y /\
      (forall z : Real,
        Set.Icc x y z ->
          exists a : Nat -> Nat,
            positive_nat_seq a /\
            (forall n : Nat, beta n <= a n /\ a n <= gamma n) /\
            (negative_completion_interval d w beta gamma N a) z) := by
  classical
  rcases hendpoint N hNinf with
    ⟨uEnd, vEnd, huEnd_pos, hvEnd_pos, huEnd_bounds, hvEnd_bounds, _, _, hspan⟩
  rcases negative_admissible_prefix_grid_path (d := d) (beta := beta) (gamma := gamma)
      hadm N with
    ⟨G, _, hG_props, hG_rep, hG_path⟩
  rcases hG_rep uEnd huEnd_pos huEnd_bounds with ⟨uGrid, huGrid_mem, huGrid_agree⟩
  rcases hG_rep vEnd hvEnd_pos hvEnd_bounds with ⟨vGrid, hvGrid_mem, hvGrid_agree⟩
  rcases hG_path uGrid huGrid_mem vGrid hvGrid_mem with
    ⟨rPath, gridChain, hgrid_start, hgrid_end, hgrid_mem, hgrid_step⟩
  let L : (Nat -> Nat) -> Real := fun a =>
    ∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w a n
  let T : Real := weighted_tail d w beta (fun _ : Nat => 1) N
  let R : (Nat -> Nat) -> Real := fun a => L a + T
  have htail_nonneg : 0 <= T := by
    dsimp [T]
    exact negative_full_prefix_weighted_tail_nonneg (d := d) (w := w) (beta := beta)
      (gamma := gamma) hadm N
  have hLu : L uGrid = L uEnd := by
    dsimp [L]
    exact negative_full_prefix_partial_sum_eq_of_agree_prefix (d := d) (w := w)
      (N := N) (u := uGrid) (v := uEnd) huGrid_agree
  have hLv : L vGrid = L vEnd := by
    dsimp [L]
    exact negative_full_prefix_partial_sum_eq_of_agree_prefix (d := d) (w := w)
      (N := N) (u := vGrid) (v := vEnd) hvGrid_agree
  have hspan_grid : L (gridChain 0) + rhoInf <= R (gridChain rPath) := by
    have hspan_grid_end : L uGrid + rhoInf <= L vGrid + T := by
      rw [hLu, hLv]
      simpa [L, T] using hspan
    rw [hgrid_start, hgrid_end]
    simpa [R] using hspan_grid_end
  have hcover_grid :
      forall i : Nat, i <= rPath ->
        forall z : Real, L (gridChain 0) <= z -> z <= R (gridChain i) ->
          exists a : Nat -> Nat,
            positive_nat_seq a /\
            (forall n : Nat, beta n <= a n /\ a n <= gamma n) /\
            (negative_completion_interval d w beta gamma N a) z := by
    intro i
    induction i with
    | zero =>
        intro hi z hzleft hzright
        have hgrid0_mem : G (gridChain 0) := hgrid_mem 0 hi
        rcases hG_props (gridChain 0) hgrid0_mem with ⟨hpos, hbounds⟩
        refine ⟨gridChain 0, hpos, hbounds, ?_⟩
        simpa [negative_completion_interval, L, R, T] using
          (show Set.Icc (L (gridChain 0)) (R (gridChain 0)) z from ⟨hzleft, hzright⟩)
    | succ i ih =>
        intro hi z hzleft hzright
        by_cases hzprev : z <= R (gridChain i)
        · exact ih (Nat.le_trans (Nat.le_succ i) hi) z hzleft hzprev
        · have hi_lt : i < rPath := Nat.lt_of_succ_le hi
          have hgrid_i_mem : G (gridChain i) :=
            hgrid_mem i (Nat.le_trans (Nat.le_succ i) hi)
          have hgrid_succ_mem : G (gridChain (i + 1)) := hgrid_mem (i + 1) hi
          rcases hG_props (gridChain i) hgrid_i_mem with ⟨hpos_i, hbounds_i⟩
          rcases hG_props (gridChain (i + 1)) hgrid_succ_mem with
            ⟨hpos_succ, hbounds_succ⟩
          rcases hgrid_step i hi_lt with ⟨k, hklt, hkstep, hkother⟩
          have hadj :
              exists k : Nat,
                k < N + d /\
                ((gridChain i k + 1 = gridChain (i + 1) k) \/
                  (gridChain (i + 1) k + 1 = gridChain i k)) /\
                (forall n : Nat, n < N + d -> Not (n = k) ->
                  gridChain i n = gridChain (i + 1) n) := by
            refine ⟨k, hklt, hkstep, ?_⟩
            intro n hn hnk
            exact (hkother n hn hnk).symm
          rcases hbridge N hNb (gridChain i) (gridChain (i + 1)) hpos_i hpos_succ
              hbounds_i hbounds_succ hadj with
            ⟨rBridge, bridgeChain, hbridge_start, hbridge_end, hbridge_props,
              hbridge_overlap⟩
          let leftB : Nat -> Real := fun m => L (bridgeChain m)
          let rightB : Nat -> Real := fun m => R (bridgeChain m)
          have hnonemptyB : forall m : Nat, m <= rBridge -> leftB m <= rightB m := by
            intro m hm
            dsimp [leftB, rightB, R]
            linarith [htail_nonneg]
          have hoverlapB :
              forall m : Nat, m < rBridge ->
                exists t : Real,
                  Set.Icc (leftB m) (rightB m) t /\
                  Set.Icc (leftB (m + 1)) (rightB (m + 1)) t := by
            intro m hm
            rcases hbridge_overlap m hm with ⟨t, ht, ht_succ⟩
            refine ⟨t, ?_, ?_⟩
            · simpa [negative_completion_interval, leftB, rightB, L, R, T] using ht
            · simpa [negative_completion_interval, leftB, rightB, L, R, T] using ht_succ
          have hleft_bridge : L (gridChain i) <= z := by
            have hnonempty_i : L (gridChain i) <= R (gridChain i) := by
              dsimp [R]
              linarith [htail_nonneg]
            exact le_trans hnonempty_i (le_of_lt (lt_of_not_ge hzprev))
          rcases negative_full_prefix_finite_overlap_chain_covers rBridge leftB rightB
              hnonemptyB hoverlapB z
              (by simpa [leftB, hbridge_start] using hleft_bridge)
              (by simpa [rightB, hbridge_end] using hzright) with
            ⟨m, hm, hmem⟩
          rcases hbridge_props m hm with ⟨hpos_m, hbounds_m⟩
          refine ⟨bridgeChain m, hpos_m, hbounds_m, ?_⟩
          simpa [negative_completion_interval, leftB, rightB, L, R, T] using hmem
  refine ⟨L (gridChain 0), L (gridChain 0) + rhoInf, le_rfl, ?_⟩
  intro z hz
  exact hcover_grid rPath le_rfl z hz.1 (le_trans hz.2 hspan_grid)

@[blueprint "lem:negative-full-prefix-suffix-interval-assembly"
  (statement := /-- Let $d$ be a positive natural number, let
    $w:\operatorname{Fin}(d)\to\mathbb N$ have positive last weight, and let
    $\beta,\gamma:\mathbb N\to\mathbb N$ be interval-admissible. Assume that the
    reciprocals of $\operatorname{weighted\_window}(d,w,\beta,n)$ are summable, that
    $\beta_n/\gamma_n\to 0$, and that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to +\infty$. Then
    there is a real number $\rho>0$ such that, for every $N\in\mathbb N$, there are real
    numbers $x$ and $y$ with $x+\rho\le y$ and with the following property: every
    $z\in[x,y]$ lies in
    $\operatorname{negative\_completion\_interval}(d,w,\beta,\gamma,N,a)$ for some
    positive sequence $a:\mathbb N\to\mathbb N$ satisfying
    $\beta_n\le a_n\le\gamma_n$ for every $n$. -/)
  (proof := /-- Let $\rho_\infty>0$ and $N_\infty$ be given by
    \cref{lem:negative-full-prefix-endpoint-span-lower-bound}, and let $N_{\mathrm b}$ be
    the threshold supplied by \cref{lem:negative-full-prefix-adjacent-bridge}. Put
    $N_* = \max\{N_\infty,N_{\mathrm b}\}$. The finitely many levels below $N_*$ have a
    common positive attainable width $\rho_0$ by
    \cref{lem:negative-finite-initial-width-minimum}; set
    $\rho=\min\{\rho_\infty,\rho_0\}$. This number is positive. If $N<N_*$, the interval
    given by \cref{lem:negative-finite-initial-width-minimum} has width at least
    $\rho_0$, hence at least $\rho$. If $N\ge N_*$, then $N\ge N_\infty$ and
    $N\ge N_{\mathrm b}$, so
    \cref{lem:negative-full-prefix-large-level-interval} gives a level-$N$ interval of
    width at least $\rho_\infty$, hence at least $\rho$. These two cases prove the
    uniform assertion for every level $N$. -/)
  (title := /-- Full prefix-suffix assembly of the negative grid -/)
  (latexEnv := "lemma")]
lemma negative_full_prefix_suffix_interval_assembly
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    exists rho : Real, 0 < rho /\
      forall N : Nat,
        exists x y : Real,
          x + rho <= y /\
          (forall z : Real,
            Set.Icc x y z ->
              exists a : Nat -> Nat,
                positive_nat_seq a /\
                (forall n : Nat, beta n <= a n /\ a n <= gamma n) /\
                (negative_completion_interval d w beta gamma N a) z) := by
  classical
  rcases negative_full_prefix_endpoint_span_lower_bound (d := d) (w := w) (beta := beta)
      (gamma := gamma) hd hlast hadm hsum hsep hcond with
    ⟨rhoInf, hrhoInf, Ninf, hendpoint⟩
  rcases negative_full_prefix_adjacent_bridge (d := d) (w := w) (beta := beta)
      (gamma := gamma) hd hlast hadm hsum hsep hcond with
    ⟨Nb, hbridge⟩
  let Nstar : Nat := max Ninf Nb
  rcases negative_finite_initial_width_minimum (d := d) (w := w) (beta := beta)
      (gamma := gamma) hd hlast hadm hsum Nstar with
    ⟨rho0, hrho0, hfinite⟩
  let rho : Real := min rhoInf rho0
  have hrho : 0 < rho := by
    exact lt_min hrhoInf hrho0
  refine ⟨rho, hrho, ?_⟩
  intro N
  by_cases hsmall : N < Nstar
  · rcases hfinite N hsmall with ⟨x, y, hxy, hmem⟩
    refine ⟨x, y, ?_, hmem⟩
    have hrho_le : rho <= rho0 := by
      exact min_le_right rhoInf rho0
    linarith
  · have hNstar : Nstar <= N := le_of_not_gt hsmall
    have hNinf : Ninf <= N := Nat.le_trans (Nat.le_max_left Ninf Nb) hNstar
    have hNb : Nb <= N := Nat.le_trans (Nat.le_max_right Ninf Nb) hNstar
    rcases negative_full_prefix_large_level_interval (d := d) (w := w) (beta := beta)
        (gamma := gamma) (hadm := hadm) (rhoInf := rhoInf) hrhoInf
        (Ninf := Ninf) (Nb := Nb) (N := N) hNinf hNb hendpoint hbridge with
      ⟨x, y, hxy, hmem⟩
    refine ⟨x, y, ?_, hmem⟩
    have hrho_le : rho <= rhoInf := by
      exact min_le_left rhoInf rho0
    linarith

@[blueprint "lem:negative-grid-uniform-width-assembly"
  (statement := /-- Let $d$ be a positive natural number, let
    $w:\operatorname{Fin}(d)\to\mathbb N$ satisfy $1\le w_j$ for every
    $j:\operatorname{Fin}(d)$ with $j+1=d$, and let
    $\beta,\gamma:\mathbb N\to\mathbb N$ be positive nondecreasing sequences with
    $\beta_n\le\gamma_n$ for every $n$. Assume that
    $\sum_{n=0}^\infty \operatorname{weighted\_window}(d,w,\beta,n)^{-1}$ is summable,
    that $(\beta_n:\mathbb R)/(\gamma_n:\mathbb R)\to 0$, and that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to +\infty$. Then
    there exists $\rho>0$ such that, for every $N\in\mathbb N$, there are real numbers
    $x$ and $y$ satisfying $x+\rho\le y$ and such that every $z\in[x,y]$ belongs to
    $\operatorname{negative\_completion\_interval}(d,w,\beta,\gamma,N,a)$ for some
    positive sequence $a:\mathbb N\to\mathbb N$ satisfying
    $\beta_n\le a_n\le\gamma_n$ for every $n$. -/)
  (proof := /-- Apply \cref{lem:negative-full-prefix-suffix-interval-assembly} with the
    same data $d$, $w$, $\beta$, and $\gamma$, and with the hypotheses that $d>0$, the
    last weight is positive, $(\beta,\gamma)$ is interval-admissible,
    $\sum_{n=0}^\infty \operatorname{weighted\_window}(d,w,\beta,n)^{-1}$ is summable,
    $(\beta_n:\mathbb R)/(\gamma_n:\mathbb R)\to 0$, and
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to +\infty$. Its
    conclusion is exactly the displayed existence of a single $\rho>0$ whose associated
    level-$N$ intervals are contained in the corresponding negative completion attainable
    sets. -/)
  (title := /-- Uniform width from the full negative grid -/)
  (latexEnv := "lemma")]
lemma negative_grid_uniform_width_assembly
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    exists rho : Real, 0 < rho /\
      forall N : Nat,
        exists x y : Real,
          x + rho <= y /\
          (forall z : Real,
            Set.Icc x y z ->
              exists a : Nat -> Nat,
                positive_nat_seq a /\
                (forall n : Nat, beta n <= a n /\ a n <= gamma n) /\
                (negative_completion_interval d w beta gamma N a) z) := by
  exact negative_full_prefix_suffix_interval_assembly hd hlast hadm hsum hsep hcond

@[blueprint "lem:negative-finite-grid-interval-coverage"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be positive nondecreasing
    sequences with $\beta_n\le\gamma_n$ for every $n$. Assume that
    $\sum_{n=0}^{\infty}\operatorname{weighted\_window}(d,w,\beta,n)^{-1}$ is summable,
    that $(\beta_n:\mathbb R)/(\gamma_n:\mathbb R)\to 0$, and that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to+\infty$. Then
    there exists $\rho>0$ such that, for every $N\in\mathbb N$, there are a set
    $U_N\subseteq\mathbb R$ and a finite set $F_N$ of sequences
    $\mathbb N\to\mathbb N$ with the following properties. A real number $z$ lies in
    $U_N$ if and only if $z$ lies in the level-$N$ negative-completion interval attached
    to some positive sequence $a$ satisfying $\beta_n\le a_n\le\gamma_n$ for every $n$.
    Every member of $F_N$ is positive and satisfies these same coordinatewise bounds;
    every such sequence $a$ has a member $u\in F_N$ with $u_n=a_n$ for all $n<N+d$;
    the level-$N$ intervals attached to members of $F_N$ cover $U_N$; and $U_N$ contains
    a closed interval $[x,y]$ with $x+\rho\le y$. -/)
  (proof := /-- Apply \cref{lem:negative-grid-uniform-width-assembly} to obtain a number
    $\rho>0$ such that, for every level $N$, the canonical attainable set defined through
    \cref{def:negative-completion-interval} contains a closed interval
    $[x_N,y_N]$ with $x_N+\rho\le y_N$. For this fixed $N$, apply
    \cref{lem:negative-admissible-cylinder-cover} to obtain the set $U_N$ and the finite
    admissible prefix set $F_N$. The cover lemma gives the displayed equivalence defining
    $U_N$, the positivity and coordinatewise bounds for every member of $F_N$, the
    prefix-representative property below $N+d$, and the covering of $U_N$ by the
    level-$N$ completion intervals attached to members of $F_N$. The interval supplied by
    \cref{lem:negative-grid-uniform-width-assembly} is contained in the right-hand side of
    this defining equivalence, hence in $U_N$. Combining these witnesses for every level
    gives the asserted uniform finite-grid interval coverage. -/)
  (title := /-- Finite grid interval coverage for negative completions -/)
  (latexEnv := "lemma")]
lemma negative_finite_grid_interval_coverage
    {d : ℕ} {w : Fin d → ℕ} {beta gamma : ℕ → ℕ}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : ℕ => (weighted_window d w beta n)⁻¹))
    (hsep : Filter.Tendsto
      (fun n : ℕ => (beta n : ℝ) / (gamma n : ℝ)) Filter.atTop (𝓝 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    ∃ rho : ℝ, 0 < rho ∧
      ∀ N : ℕ,
        ∃ U : Set ℝ,
          (∀ z : ℝ, z ∈ U ↔
            ∃ a : ℕ → ℕ,
              positive_nat_seq a ∧
              (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
              z ∈ negative_completion_interval d w beta gamma N a) ∧
          ∃ F : Finset (ℕ → ℕ),
            (∀ u : ℕ → ℕ, u ∈ F →
              positive_nat_seq u ∧
              (∀ n : ℕ, beta n ≤ u n ∧ u n ≤ gamma n)) ∧
            (∀ a : ℕ → ℕ,
              positive_nat_seq a →
              (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) →
                ∃ u : ℕ → ℕ,
                  u ∈ F ∧ (∀ n : ℕ, n < N + d → u n = a n)) ∧
            (∀ z : ℝ, z ∈ U →
              ∃ u : ℕ → ℕ,
                u ∈ F ∧ z ∈ negative_completion_interval d w beta gamma N u) ∧
            ∃ x y : ℝ, x + rho ≤ y ∧ Set.Icc x y ⊆ U := by
  rcases negative_grid_uniform_width_assembly hd hlast hadm hsum hsep hcond with
    ⟨rho, hrho, hgrid⟩
  refine ⟨rho, hrho, ?_⟩
  intro N
  rcases negative_admissible_cylinder_cover (d := d) (w := w) (beta := beta)
      (gamma := gamma) hadm N with
    ⟨U, hU, F, hFpos, hFprefix, hFcover⟩
  rcases hgrid N with ⟨x, y, hxy, hinterval⟩
  refine ⟨U, hU, ?_⟩
  refine ⟨F, hFpos, hFprefix, hFcover, ?_⟩
  refine ⟨x, y, hxy, ?_⟩
  intro z hz
  exact (hU z).2 (hinterval z hz)

@[blueprint "lem:negative-uniform-positive-width-attainable-cover"
  (statement := /-- Let $d$ be a positive natural number, let
    $w:\operatorname{Fin}(d)\to\mathbb N$ have positive last weight, and let
    $\beta,\gamma:\mathbb N\to\mathbb N$ be positive non-decreasing sequences with
    $\beta_n\le\gamma_n$ for every $n$. Assume that
    $\left(\operatorname{weighted\_window}(d,w,\beta,n)\right)^{-1}$ is summable, that
    $(\beta_n:\mathbb R)/(\gamma_n:\mathbb R)\to 0$, and that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to+\infty$. Then
    there exists $\rho>0$ such that, for every $N\in\mathbb N$, there are real numbers
    $x$ and $y$ with $x+\rho\le y$ and $[x,y]$ contained in the set of all real numbers
    $z$ for which there exists a positive integer sequence $a:\mathbb N\to\mathbb N$
    satisfying $\beta_n\le a_n\le\gamma_n$ for every $n$ and
    $z\in\operatorname{negative\_completion\_interval}(d,w,\beta,\gamma,N,a)$. -/)
  (proof := /-- Apply \cref{lem:negative-finite-grid-interval-coverage}, whose finite
    prefix-grid representation is supplied by \cref{lem:negative-admissible-cylinder-cover}
    and whose adjacent-gap control is supplied by \cref{lem:negative-finite-gap-control}.
    It gives a number $\rho>0$ and, for every $N$, a set $U_N$ which is exactly the
    canonical level-$N$ attainable set defined using
    \cref{def:negative-completion-interval}, together with points $x_N\le y_N$ satisfying
    $x_N+\rho\le y_N$ and $[x_N,y_N]\subseteq U_N$. Replacing membership in $U_N$ by this
    defining equivalence gives the required inclusion of $\operatorname{Set.Icc}(x_N,y_N)$
    in the displayed canonical attainable set for that level. -/)
  (title := /-- Uniform positive-width attainable cover in the negative construction -/)
  (latexEnv := "lemma")]
lemma negative_uniform_positive_width_attainable_cover
    {d : ℕ} {w : Fin d → ℕ} {beta gamma : ℕ → ℕ}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : ℕ => (weighted_window d w beta n)⁻¹))
    (hsep : Filter.Tendsto
      (fun n : ℕ => (beta n : ℝ) / (gamma n : ℝ)) Filter.atTop (𝓝 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    ∃ rho : ℝ, 0 < rho ∧
      ∀ N : ℕ, ∃ x y : ℝ, x + rho ≤ y ∧
        Set.Icc x y ⊆
          {z : ℝ |
            ∃ a : ℕ → ℕ,
              positive_nat_seq a ∧
              (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
              z ∈ negative_completion_interval d w beta gamma N a} := by
  have hgap := negative_finite_gap_control (d := d) (w := w) (beta := beta)
    (gamma := gamma) hd hlast hadm hsum hsep hcond
  have hcyl := negative_admissible_cylinder_cover (d := d) (w := w) (beta := beta)
    (gamma := gamma) hadm
  rcases negative_finite_grid_interval_coverage (d := d) (w := w) (beta := beta)
      (gamma := gamma) hd hlast hadm hsum hsep hcond with
    ⟨rho, hrho, hgrid⟩
  refine ⟨rho, hrho, ?_⟩
  intro N
  rcases hgrid N with ⟨U, hU, F, hFpos, hFprefix, hFcover, x, y, hxy, hinterval⟩
  refine ⟨x, y, hxy, ?_⟩
  intro z hz
  exact (hU z).1 (hinterval hz)

@[blueprint "lem:negative-gap-connected-interval-cover"
  (statement := /-- Let $d$ be a positive natural number, let
    $w:\operatorname{Fin}(d)\to\mathbb N$ have positive last weight, and let
    $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible interval data, i.e. positive
    non-decreasing sequences with $\beta_n\le\gamma_n$ for every $n$. Assume that
    $\left(\operatorname{weighted\_window}(d,w,\beta,n)\right)^{-1}$ is summable, that
    $(\beta_n:\mathbb R)/(\gamma_n:\mathbb R)\to 0$, and that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to+\infty$. Then
    there exists a family of sets $U_N\subseteq\mathbb R$ such that every
    $z\in U_N$ lies in the level-$N$ negative completion interval attached to some
    positive sequence $a:\mathbb N\to\mathbb N$ satisfying
    $\beta_n\le a_n\le\gamma_n$ for every $n$, the family is nested
    $U_{N+1}\subseteq U_N$ for every $N$, and there is a number $\rho>0$ such that for
    every $N$ there are real numbers $x_N,y_N$ with $x_N+\rho\le y_N$ and
    $[x_N,y_N]\subseteq U_N$. -/)
  (proof := /-- For each $N$, set $U_N$ to be the set of all real numbers lying in a
    level-$N$ negative completion interval attached to a positive sequence satisfying
    $\beta_n\le a_n\le\gamma_n$. The membership assertion is immediate from this
    definition. To prove nesting, let $z\in U_{N+1}$ be realized by such a sequence $a$.
    Unfolding \cref{def:negative-completion-interval}, the level-$(N+1)$ left endpoint is
    the level-$N$ left endpoint plus the non-negative reciprocal of the corresponding
    $a$-window; this non-negativity follows from \cref{def:positive-nat-seq} and
    \cref{def:weighted-window}. For the right endpoint, \cref{def:interval-admissible}
    gives positivity of $\beta$, and \cref{def:weighted-tail} splits the lower beta-tail
    after $N$ into its first reciprocal beta-window term plus the lower beta-tail after
    $N+1$. Since $\beta_n\le a_n$ and all weights are natural numbers,
    \cref{def:weighted-window} gives that the reciprocal $a$-window term is at most the
    reciprocal beta-window term. Hence the level-$(N+1)$ completion interval for $a$ is
    contained in the level-$N$ completion interval for $a$, and so
    $U_{N+1}\subseteq U_N$. Finally,
    \cref{lem:negative-uniform-positive-width-attainable-cover} supplies a single
    $\rho>0$ and, at every level, a closed interval of length at least $\rho$ contained in
    this canonical set. -/)
  (title := /-- Connected finite cover from the negative gap estimate -/)
  (latexEnv := "lemma")]
lemma negative_gap_connected_interval_cover
    {d : ℕ} {w : Fin d → ℕ} {beta gamma : ℕ → ℕ}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : ℕ => (weighted_window d w beta n)⁻¹))
    (hsep : Filter.Tendsto
      (fun n : ℕ => (beta n : ℝ) / (gamma n : ℝ)) Filter.atTop (𝓝 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    ∃ U : ℕ → Set ℝ,
      (∀ N : ℕ, ∀ z : ℝ, z ∈ U N →
        ∃ a : ℕ → ℕ,
          positive_nat_seq a ∧
          (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
          z ∈ negative_completion_interval d w beta gamma N a) ∧
      (∀ N : ℕ, U (N + 1) ⊆ U N) ∧
      ∃ rho : ℝ, 0 < rho ∧
        ∀ N : ℕ, ∃ x y : ℝ, x + rho ≤ y ∧ Set.Icc x y ⊆ U N := by
  classical
  let U : ℕ → Set ℝ := fun N : ℕ =>
    {z : ℝ |
      ∃ a : ℕ → ℕ,
        positive_nat_seq a ∧
        (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
        z ∈ negative_completion_interval d w beta gamma N a}
  refine ⟨U, ?_, ?_, ?_⟩
  · intro N z hz
    simpa [U] using hz
  · intro N z hz
    rcases (show
        ∃ a : ℕ → ℕ,
          positive_nat_seq a ∧
          (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
          z ∈ negative_completion_interval d w beta gamma (N + 1) a from by
        simpa [U] using hz) with ⟨a, ha_pos, ha_bounds, hzint⟩
    change
      ∃ a : ℕ → ℕ,
        positive_nat_seq a ∧
        (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
        z ∈ negative_completion_interval d w beta gamma N a
    refine ⟨a, ha_pos, ha_bounds, ?_⟩
    have hbeta_pos : positive_nat_seq beta := hadm.1
    have hbeta_le_a : ∀ n : ℕ, beta n ≤ a n := fun n : ℕ => (ha_bounds n).1
    have hwin_beta_pos : ∀ n : ℕ, 0 < weighted_window d w beta n := by
      intro n
      unfold weighted_window
      refine Finset.prod_pos ?_
      intro j hj
      have hpos : 0 < (beta (n + j.val) : ℝ) := by
        exact_mod_cast hbeta_pos (n + j.val)
      exact pow_pos hpos (w j)
    have hwin_a_pos : ∀ n : ℕ, 0 < weighted_window d w a n := by
      intro n
      unfold weighted_window
      refine Finset.prod_pos ?_
      intro j hj
      have hpos : 0 < (a (n + j.val) : ℝ) := by
        exact_mod_cast ha_pos (n + j.val)
      exact pow_pos hpos (w j)
    have hwin_le : ∀ n : ℕ, weighted_window d w beta n ≤ weighted_window d w a n := by
      intro n
      unfold weighted_window
      refine Finset.prod_le_prod ?_ ?_
      · intro j hj
        have hnonneg : 0 ≤ (beta (n + j.val) : ℝ) := by
          exact_mod_cast Nat.zero_le (beta (n + j.val))
        exact pow_nonneg hnonneg (w j)
      · intro j hj
        have hnonneg : 0 ≤ (beta (n + j.val) : ℝ) := by
          exact_mod_cast Nat.zero_le (beta (n + j.val))
        have hle : (beta (n + j.val) : ℝ) ≤ (a (n + j.val) : ℝ) := by
          exact_mod_cast hbeta_le_a (n + j.val)
        exact pow_le_pow_left₀ hnonneg hle (w j)
    have hterm_nonneg :
        0 ≤ (1 : ℝ) / weighted_window d w a (N + 1) := by
      exact div_nonneg zero_le_one (le_of_lt (hwin_a_pos (N + 1)))
    have hterm_le :
        (1 : ℝ) / weighted_window d w a (N + 1) ≤
          (1 : ℝ) / weighted_window d w beta (N + 1) := by
      rw [one_div, one_div]
      exact (inv_le_inv₀ (hwin_a_pos (N + 1)) (hwin_beta_pos (N + 1))).2
        (hwin_le (N + 1))
    have hsum_beta_tail :
        Summable (fun m : ℕ =>
          (1 : ℝ) / weighted_window d w beta (N + 1 + m)) := by
      have hsum_one :
          Summable (fun n : ℕ => (1 : ℝ) / weighted_window d w beta n) := by
        simpa [one_div] using hsum
      have hinj : Function.Injective (fun m : ℕ => N + 1 + m) := by
        intro x y hxy
        exact Nat.add_left_cancel hxy
      simpa [Function.comp_def] using hsum_one.comp_injective hinj
    have htail_split :
        weighted_tail d w beta (fun _ : ℕ => 1) N =
          (1 : ℝ) / weighted_window d w beta (N + 1) +
            weighted_tail d w beta (fun _ : ℕ => 1) (N + 1) := by
      rw [weighted_tail, weighted_tail]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        hsum_beta_tail.tsum_eq_zero_add
    rw [negative_completion_interval] at hzint ⊢
    rcases hzint with ⟨hz_left, hz_right⟩
    constructor
    · calc
        (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w a n)
            ≤ (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w a n) +
                (1 : ℝ) / weighted_window d w a (N + 1) := by
          exact le_add_of_nonneg_right hterm_nonneg
        _ = ∑ n ∈ Finset.range (N + 1 + 1),
                (1 : ℝ) / weighted_window d w a n := by
          exact (Finset.sum_range_succ
            (fun n : ℕ => (1 : ℝ) / weighted_window d w a n) (N + 1)).symm
        _ ≤ z := by simpa [Nat.add_assoc] using hz_left
    · calc
        z ≤ (∑ n ∈ Finset.range (N + 1 + 1),
              (1 : ℝ) / weighted_window d w a n) +
            weighted_tail d w beta (fun _ : ℕ => 1) (N + 1) := by
          simpa [Nat.add_assoc] using hz_right
        _ = ((∑ n ∈ Finset.range (N + 1),
              (1 : ℝ) / weighted_window d w a n) +
            (1 : ℝ) / weighted_window d w a (N + 1)) +
            weighted_tail d w beta (fun _ : ℕ => 1) (N + 1) := by
          rw [Finset.sum_range_succ]
        _ ≤ ((∑ n ∈ Finset.range (N + 1),
              (1 : ℝ) / weighted_window d w a n) +
            (1 : ℝ) / weighted_window d w beta (N + 1)) +
            weighted_tail d w beta (fun _ : ℕ => 1) (N + 1) := by
          linarith
        _ = (∑ n ∈ Finset.range (N + 1),
              (1 : ℝ) / weighted_window d w a n) +
            weighted_tail d w beta (fun _ : ℕ => 1) N := by
          rw [htail_split]
          ring
  · rcases negative_uniform_positive_width_attainable_cover (d := d) (w := w)
      (beta := beta) (gamma := gamma) hd hlast hadm hsum hsep hcond with
      ⟨rho, hrho, hwide⟩
    refine ⟨rho, hrho, ?_⟩
    intro N
    rcases hwide N with ⟨x, y, hxy, hsub⟩
    refine ⟨x, y, hxy, ?_⟩
    simpa [U] using hsub

@[blueprint "lem:negative-nested-positive-width-selection"
  (statement := /-- Suppose that there exists a family of sets $U_N\subseteq\mathbb R$
    such that every $z\in U_N$ lies in the level-$N$ negative completion interval attached
    to some positive sequence $a$ satisfying $\beta_n\le a_n\le\gamma_n$ for every $n$,
    the family is nested in the sense that $U_{N+1}\subseteq U_N$, and, for some
    $\rho>0$, every $U_N$ contains a closed interval $[x_N,y_N]$ with
    $x_N+\rho\le y_N$. Then there is a nested family of closed intervals $I_N$, all with
    lengths bounded below by a common positive number, such that every $z\in I_N$ lies in
    the level-$N$ negative completion interval attached to some positive sequence $a$
    satisfying $\beta_n\le a_n\le\gamma_n$ for every $n$. -/)
  (proof := /-- Choose $U_N$, the common width $\rho>0$, and intervals
    $[x_N,y_N]\subseteq U_N$ with $x_N+\rho\le y_N$. By
    \cref{def:negative-completion-interval}, the level-zero completion interval has left
    endpoint $1/(a_0^{w_0}\cdots a_{d-1}^{w_{d-1}})$ and right endpoint obtained by adding
    the fixed beta-tail from \cref{def:weighted-tail}. Since \cref{def:weighted-window}
    is a product of powers of positive integers, every such left endpoint lies between
    $0$ and $1$. Hence every point of $U_0$ is contained in one fixed bounded real
    interval, and therefore all endpoint pairs $(x_N,y_N)$ lie in a compact rectangle.
    Extract a convergent subsequence $(x_{\phi(k)},y_{\phi(k)})$ with limit $(x,y)$. The
    inequalities $x_{\phi(k)}+\rho\le y_{\phi(k)}$ pass to the limit, so $x+\rho\le y$.
    Set $I_N=[x+\rho/3,x+2\rho/3]$ for every $N$. For any fixed $N$ and any
    $z\in I_N$, convergence gives a sufficiently large $k$ such that $N\le\phi(k)$ and
    $x_{\phi(k)}\le z\le y_{\phi(k)}$. Since the sets are nested,
    $[x_{\phi(k)},y_{\phi(k)}]\subseteq U_{\phi(k)}\subseteq U_N$, so $z\in U_N$.
    Applying the defining realization property of $U_N$ gives the required positive
    sequence $a$ with $\beta_n\le a_n\le\gamma_n$ and places $z$ in the level-$N$
    negative completion interval. -/)
  (title := /-- Nested positive-width selection from attainable covers -/)
  (latexEnv := "lemma")]
lemma negative_nested_positive_width_selection
    {d : ℕ} {w : Fin d → ℕ} {beta gamma : ℕ → ℕ}
    (hU : ∃ U : ℕ → Set ℝ,
      (∀ N : ℕ, ∀ z : ℝ, z ∈ U N →
        ∃ a : ℕ → ℕ,
          positive_nat_seq a ∧
          (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
          z ∈ negative_completion_interval d w beta gamma N a) ∧
      (∀ N : ℕ, U (N + 1) ⊆ U N) ∧
      ∃ rho : ℝ, 0 < rho ∧
        ∀ N : ℕ, ∃ x y : ℝ, x + rho ≤ y ∧ Set.Icc x y ⊆ U N) :
    ∃ I : ℕ → Set ℝ,
      (∃ rho : ℝ, 0 < rho ∧
        ∀ N : ℕ, ∃ x y : ℝ, x + rho ≤ y ∧ I N = Set.Icc x y) ∧
      (∀ N : ℕ, I (N + 1) ⊆ I N) ∧
      (∀ N : ℕ, ∀ z : ℝ, z ∈ I N →
        ∃ a : ℕ → ℕ,
          positive_nat_seq a ∧
          (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
          z ∈ negative_completion_interval d w beta gamma N a) := by
  classical
  rcases hU with ⟨U, hmemU, hnestU, rho, hrho, hwideU⟩
  choose x y hxy hIccU using hwideU
  have hantiU : Antitone U := antitone_nat_of_succ_le hnestU
  have hwindow_one_le : ∀ a : ℕ → ℕ, positive_nat_seq a →
      1 ≤ weighted_window d w a 0 := by
    intro a hpos
    simpa [weighted_window] using
      (Finset.one_le_prod (s := (Finset.univ : Finset (Fin d)))
        (f := fun j : Fin d => ((a (0 + j.val) : ℝ) ^ w j)) (by
          intro j
          exact one_le_pow₀ (by
            have hj : (1 : ℕ) ≤ a (0 + j.val) := hpos (0 + j.val)
            exact_mod_cast hj)) :
        (1 : ℝ) ≤ ∏ j ∈ (Finset.univ : Finset (Fin d)),
          ((a (0 + j.val) : ℝ) ^ w j))
  let tail0 : ℝ := weighted_tail d w beta (fun _ : ℕ => 1) 0
  have hU0_bounds : ∀ z : ℝ, z ∈ U 0 → 0 ≤ z ∧ z ≤ 1 + tail0 := by
    intro z hz
    rcases hmemU 0 z hz with ⟨a, hposa, _hbounda, hzint⟩
    rw [negative_completion_interval] at hzint
    have hone : 1 ≤ weighted_window d w a 0 := hwindow_one_le a hposa
    have hposwin : 0 < weighted_window d w a 0 := lt_of_lt_of_le zero_lt_one hone
    have hsum_eq :
        (∑ n ∈ Finset.range (0 + 1), (1 : ℝ) / weighted_window d w a n) =
          (weighted_window d w a 0)⁻¹ := by
      simp [one_div]
    have hsum_nonneg :
        0 ≤ ∑ n ∈ Finset.range (0 + 1), (1 : ℝ) / weighted_window d w a n := by
      rw [hsum_eq]
      exact inv_nonneg.mpr (le_of_lt hposwin)
    have hsum_le_one :
        (∑ n ∈ Finset.range (0 + 1), (1 : ℝ) / weighted_window d w a n) ≤ 1 := by
      rw [hsum_eq]
      exact inv_le_one_of_one_le₀ hone
    constructor
    · exact le_trans hsum_nonneg hzint.1
    · dsimp [tail0]
      have hsum_tail_le :
          (∑ n ∈ Finset.range (0 + 1), (1 : ℝ) / weighted_window d w a n) +
              weighted_tail d w beta (fun _ : ℕ => 1) 0 ≤
            1 + weighted_tail d w beta (fun _ : ℕ => 1) 0 := by
        linarith [hsum_le_one]
      exact le_trans hzint.2 hsum_tail_le
  have hxU0 : ∀ N : ℕ, x N ∈ U 0 := by
    intro N
    have hle : x N ≤ y N := by linarith [hxy N, hrho]
    exact hantiU (Nat.zero_le N) (hIccU N ⟨le_rfl, hle⟩)
  have hyU0 : ∀ N : ℕ, y N ∈ U 0 := by
    intro N
    have hle : x N ≤ y N := by linarith [hxy N, hrho]
    exact hantiU (Nat.zero_le N) (hIccU N ⟨hle, le_rfl⟩)
  have hx_bounds : ∀ N : ℕ, (0 : ℝ) ≤ x N ∧ x N ≤ 1 + tail0 := by
    intro N
    exact hU0_bounds (x N) (hxU0 N)
  have hy_bounds : ∀ N : ℕ, (0 : ℝ) ≤ y N ∧ y N ≤ 1 + tail0 := by
    intro N
    exact hU0_bounds (y N) (hyU0 N)
  have hcompact_Icc : IsCompact (Set.Icc (0 : ℝ) (1 + tail0)) := isCompact_Icc
  have hcompact :
      IsCompact (Set.Icc (0 : ℝ) (1 + tail0) ×ˢ Set.Icc (0 : ℝ) (1 + tail0)) :=
    hcompact_Icc.prod hcompact_Icc
  have hpair_mem : ∀ N : ℕ,
      ((x N, y N) : ℝ × ℝ) ∈
        Set.Icc (0 : ℝ) (1 + tail0) ×ˢ Set.Icc (0 : ℝ) (1 + tail0) := by
    intro N
    exact ⟨hx_bounds N, hy_bounds N⟩
  obtain ⟨p, _hpK, φ, hφmono, hφtendsto⟩ :=
    hcompact.tendsto_subseq' (x := fun N : ℕ => ((x N, y N) : ℝ × ℝ))
      (Filter.Frequently.of_forall hpair_mem)
  have hx_tendsto : Filter.Tendsto (fun k : ℕ => x (φ k)) Filter.atTop (𝓝 p.1) := by
    simpa [Function.comp_def] using hφtendsto.fst_nhds
  have hy_tendsto : Filter.Tendsto (fun k : ℕ => y (φ k)) Filter.atTop (𝓝 p.2) := by
    simpa [Function.comp_def] using hφtendsto.snd_nhds
  have hlim_width : p.1 + rho ≤ p.2 := by
    have hx_add : Filter.Tendsto (fun k : ℕ => x (φ k) + rho) Filter.atTop
        (𝓝 (p.1 + rho)) := hx_tendsto.add_const rho
    have hle_ev : ∀ᶠ k in Filter.atTop, x (φ k) + rho ≤ y (φ k) :=
      Filter.Eventually.of_forall (fun k => hxy (φ k))
    exact le_of_tendsto_of_tendsto hx_add hy_tendsto hle_ev
  let A : ℝ := p.1 + rho / 3
  let B : ℝ := p.1 + 2 * rho / 3
  have hfinal_subset : ∀ N : ℕ, Set.Icc A B ⊆ U N := by
    intro N z hz
    have hxEv : ∀ᶠ k in Filter.atTop, x (φ k) ≤ p.1 + rho / 4 :=
      hx_tendsto.eventually_le_const (by linarith [hrho])
    have hyEv : ∀ᶠ k in Filter.atTop, p.1 + 3 * rho / 4 ≤ y (φ k) :=
      hy_tendsto.eventually_const_le (by linarith [hrho, hlim_width])
    have hNEv : ∀ᶠ k in Filter.atTop, N ≤ k := Filter.eventually_ge_atTop N
    rcases ((hxEv.and hyEv).and hNEv).exists with ⟨k, ⟨⟨hxk, hyk⟩, hkN⟩⟩
    have hNφ : N ≤ φ k := le_trans hkN (hφmono.id_le k)
    apply hantiU hNφ
    apply hIccU (φ k)
    constructor
    · calc
        x (φ k) ≤ p.1 + rho / 4 := hxk
        _ ≤ A := by dsimp [A]; linarith [hrho]
        _ ≤ z := hz.1
    · calc
        z ≤ B := hz.2
        _ ≤ p.1 + 3 * rho / 4 := by dsimp [B]; linarith [hrho]
        _ ≤ y (φ k) := hyk
  refine ⟨fun _ : ℕ => Set.Icc A B, ?_, ?_, ?_⟩
  · refine ⟨rho / 3, ?_, ?_⟩
    · linarith [hrho]
    · intro N
      refine ⟨A, B, ?_, rfl⟩
      dsimp [A, B]
      linarith [hrho]
  · intro N
    exact Set.Subset.rfl
  · intro N z hz
    exact hmemU N z (hfinal_subset N hz)

@[blueprint "lem:negative-completion-interval-overlap"
  (statement := /-- Let $d\in\mathbb N$ with $0<d$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$ have positive last weight, and let
    $\beta,\gamma:\mathbb N\to\mathbb N$ satisfy \cref{def:interval-admissible}.
    Assume that
    $\sum_n (\operatorname{weighted\_window}(d,w,\beta,n))^{-1}$ converges, that
    $(\beta_n:\mathbb R)/(\gamma_n:\mathbb R)\to 0$, and that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to+\infty$.
    Then there is a sequence $I:\mathbb N\to\mathcal P(\mathbb R)$ such that, for some
    $\rho>0$, every $I_N$ is a closed interval $[x_N,y_N]$ with
    $x_N+\rho\le y_N$, the inclusions $I_{N+1}\subseteq I_N$ hold for all $N$, and every
    $z\in I_N$ belongs to \cref{def:negative-completion-interval} at level $N$ for some
    positive sequence $a:\mathbb N\to\mathbb N$ satisfying
    $\beta_n\le a_n\le\gamma_n$ for every $n$. -/)
  (proof := /-- First apply \cref{lem:negative-gap-connected-interval-cover} to the
    admissible interval data. It gives nested levelwise attainable sets, records that each
    of their points lies in a level-$N$ negative completion interval for an admissible
    positive sequence, and supplies a common positive lower bound for closed intervals
    contained in those attainable sets. Applying
    \cref{lem:negative-nested-positive-width-selection} to this package chooses the
    nested closed intervals $I_N$ with a common positive lower width. The membership
    assertion in the selection lemma is exactly the required realization statement for
    points of $I_N$. -/)
  (title := /-- Overlap of finite negative completion intervals -/)
  (latexEnv := "lemma")]
lemma negative_completion_interval_overlap
    {d : ℕ} {w : Fin d → ℕ} {beta gamma : ℕ → ℕ}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : ℕ => (weighted_window d w beta n)⁻¹))
    (hsep : Filter.Tendsto
      (fun n : ℕ => (beta n : ℝ) / (gamma n : ℝ)) Filter.atTop (𝓝 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    ∃ I : ℕ → Set ℝ,
      (∃ rho : ℝ, 0 < rho ∧
        ∀ N : ℕ, ∃ x y : ℝ, x + rho ≤ y ∧ I N = Set.Icc x y) ∧
      (∀ N : ℕ, I (N + 1) ⊆ I N) ∧
      (∀ N : ℕ, ∀ z : ℝ, z ∈ I N →
        ∃ a : ℕ → ℕ,
          positive_nat_seq a ∧
          (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
          z ∈ negative_completion_interval d w beta gamma N a) := by
  exact negative_nested_positive_width_selection (d := d) (w := w) (beta := beta)
    (gamma := gamma)
    (negative_gap_connected_interval_cover (d := d) (w := w) (beta := beta)
      (gamma := gamma) hd hlast hadm hsum hsep hcond)

@[blueprint "lem:negative-nested-interval-extraction"
  (statement := /-- Let $I_N$ be a nested sequence of closed real intervals, and suppose
    that their lengths are bounded below by a common positive number. Then there are real
    numbers $x<y$ such that the whole interval $[x,y]$ is contained in every $I_N$. -/)
  (proof := /-- Write $I_N=[x_N,y_N]$ with $x_N+\rho\le y_N$ for a fixed $\rho>0$.
    Nesting makes the left endpoints non-decreasing and the right endpoints
    non-increasing. Hence, for every pair of indices $M,N$, the inequality
    $x_M+\rho\le y_N$ holds: if $M\le N$ it follows from monotonicity of the left
    endpoints and the level-$N$ width bound, while if $N\le M$ it follows from the
    level-$M$ width bound and monotonicity of the right endpoints. Let $x$ be the
    supremum of the set of left endpoints and put $y=x+\rho/2$. The preceding pairwise
    inequality gives $x+\rho\le y_N$ for every $N$, and each $x_N$ is at most $x$.
    Therefore every $z$ with $x\le z\le y$ satisfies $x_N\le z\le y_N$ for every $N$,
    so $z\in I_N$ for every $N$, and $x<y$ follows from $\rho>0$. -/)
  (title := /-- Extracting a limiting interval from nested intervals -/)
  (latexEnv := "lemma")]
lemma negative_nested_interval_extraction
    (I : ℕ → Set ℝ)
    (hwidth : ∃ rho : ℝ, 0 < rho ∧
      ∀ N : ℕ, ∃ x y : ℝ, x + rho ≤ y ∧ I N = Set.Icc x y)
    (hnested : ∀ N : ℕ, I (N + 1) ⊆ I N) :
    ∃ x y : ℝ,
      x < y ∧
      ∀ z : ℝ, x ≤ z → z ≤ y → ∀ N : ℕ, z ∈ I N := by
  classical
  rcases hwidth with ⟨rho, hrho, hI⟩
  choose l r hlr hIeq using hI
  have hmem_left_succ : ∀ N : ℕ, l (N + 1) ∈ I (N + 1) := by
    intro N
    rw [hIeq (N + 1)]
    constructor
    · rfl
    · linarith [hlr (N + 1), hrho]
  have hmem_right_succ : ∀ N : ℕ, r (N + 1) ∈ I (N + 1) := by
    intro N
    rw [hIeq (N + 1)]
    constructor
    · linarith [hlr (N + 1), hrho]
    · rfl
  have hl_succ : ∀ N : ℕ, l N ≤ l (N + 1) := by
    intro N
    have hmem : l (N + 1) ∈ I N := hnested N (hmem_left_succ N)
    rw [hIeq N] at hmem
    exact hmem.1
  have hr_succ : ∀ N : ℕ, r (N + 1) ≤ r N := by
    intro N
    have hmem : r (N + 1) ∈ I N := hnested N (hmem_right_succ N)
    rw [hIeq N] at hmem
    exact hmem.2
  have hl_mono : Monotone l := monotone_nat_of_le_succ hl_succ
  have hr_anti : Antitone r := antitone_nat_of_succ_le hr_succ
  have hpair : ∀ N M : ℕ, l M + rho ≤ r N := by
    intro N M
    rcases le_total M N with hMN | hNM
    · have hleft : l M ≤ l N := hl_mono hMN
      linarith [hleft, hlr N]
    · have hright : r M ≤ r N := hr_anti hNM
      linarith [hlr M, hright]
  let S : Set ℝ := Set.range l
  have hS_nonempty : S.Nonempty := ⟨l 0, ⟨0, rfl⟩⟩
  have hS_bdd : BddAbove S := by
    refine ⟨r 0 - rho, ?_⟩
    rintro _ ⟨M, rfl⟩
    have h := hpair 0 M
    linarith
  have hleft_le_sup : ∀ N : ℕ, l N ≤ sSup S := by
    intro N
    exact le_csSup hS_bdd ⟨N, rfl⟩
  have hsup_add_le_right : ∀ N : ℕ, sSup S + rho ≤ r N := by
    intro N
    have hsup_le : sSup S ≤ r N - rho := by
      refine csSup_le hS_nonempty ?_
      rintro _ ⟨M, rfl⟩
      have h := hpair N M
      linarith
    linarith
  refine ⟨sSup S, sSup S + rho / 2, ?_, ?_⟩
  · linarith
  · intro z hz_left hz_right N
    rw [hIeq N]
    constructor
    · exact le_trans (hleft_le_sup N) hz_left
    · have hright := hsup_add_le_right N
      linarith

@[blueprint "lem:negative-tail-le-lower-tail"
  (statement := /-- Let $\beta$ and $a$ be positive integer sequences with
    $\beta_n\le a_n$ for every $n$, and assume that the reciprocal weighted windows of
    $\beta$ are summable. Then the all-ones weighted series attached to $a$ is summable,
    and for every level $M$ its tail is non-negative and is bounded above by the
    corresponding all-ones weighted tail of $\beta$. -/)
  (proof := /-- Positivity of $\beta$ and $a$, together with
    $\beta_n\le a_n$, gives
    $\operatorname{weighted\_window}_{d,w}(\beta,n)\le
    \operatorname{weighted\_window}_{d,w}(a,n)$ for every $n$ by expanding
    \cref{def:weighted-window}. Taking reciprocals gives a pointwise comparison of the
    non-negative all-ones summands. The summability hypothesis and the comparison test
    give summability for $a$; applying the same comparison to every shifted tail and using
    \cref{def:weighted-tail} gives the asserted tail inequalities. -/)
  (title := /-- Admissible tails are bounded by lower tails -/)
  (latexEnv := "lemma")]
lemma negative_tail_le_lower_tail
    {d : ℕ} {w : Fin d → ℕ} {beta a : ℕ → ℕ}
    (hbeta_pos : positive_nat_seq beta)
    (ha_pos : positive_nat_seq a)
    (hbeta_le : ∀ n : ℕ, beta n ≤ a n)
    (hsum : Summable (fun n : ℕ => (weighted_window d w beta n)⁻¹)) :
    Summable (fun n : ℕ => (1 : ℝ) / weighted_window d w a n) ∧
      ∀ M : ℕ,
        0 ≤ weighted_tail d w a (fun _ : ℕ => 1) M ∧
        weighted_tail d w a (fun _ : ℕ => 1) M ≤
          weighted_tail d w beta (fun _ : ℕ => 1) M := by
  have hwin_beta_pos : ∀ n : ℕ, 0 < weighted_window d w beta n := by
    intro n
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    have hpos : 0 < (beta (n + j.val) : ℝ) := by
      exact_mod_cast hbeta_pos (n + j.val)
    exact pow_pos hpos (w j)
  have hwin_a_pos : ∀ n : ℕ, 0 < weighted_window d w a n := by
    intro n
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    have hpos : 0 < (a (n + j.val) : ℝ) := by
      exact_mod_cast ha_pos (n + j.val)
    exact pow_pos hpos (w j)
  have hwin_le : ∀ n : ℕ, weighted_window d w beta n ≤ weighted_window d w a n := by
    intro n
    unfold weighted_window
    refine Finset.prod_le_prod ?_ ?_
    · intro j hj
      have hnonneg : 0 ≤ (beta (n + j.val) : ℝ) := by
        exact_mod_cast Nat.zero_le (beta (n + j.val))
      exact pow_nonneg hnonneg (w j)
    · intro j hj
      have hnonneg : 0 ≤ (beta (n + j.val) : ℝ) := by
        exact_mod_cast Nat.zero_le (beta (n + j.val))
      have hle : (beta (n + j.val) : ℝ) ≤ (a (n + j.val) : ℝ) := by
        exact_mod_cast hbeta_le (n + j.val)
      exact pow_le_pow_left₀ hnonneg hle (w j)
  have hterm_nonneg :
      ∀ n : ℕ, 0 ≤ (1 : ℝ) / weighted_window d w a n := by
    intro n
    exact div_nonneg zero_le_one (le_of_lt (hwin_a_pos n))
  have hterm_le :
      ∀ n : ℕ,
        (1 : ℝ) / weighted_window d w a n ≤
          (1 : ℝ) / weighted_window d w beta n := by
    intro n
    rw [one_div, one_div]
    exact (inv_le_inv₀ (hwin_a_pos n) (hwin_beta_pos n)).2 (hwin_le n)
  have hsum_a : Summable (fun n : ℕ => (1 : ℝ) / weighted_window d w a n) := by
    have hsum_beta : Summable (fun n : ℕ => (1 : ℝ) / weighted_window d w beta n) := by
      simpa [one_div] using hsum
    exact Summable.of_nonneg_of_le hterm_nonneg hterm_le hsum_beta
  refine ⟨hsum_a, ?_⟩
  intro M
  have htail_a_nonneg : 0 ≤ weighted_tail d w a (fun _ : ℕ => 1) M := by
    rw [weighted_tail]
    exact tsum_nonneg (fun m : ℕ => by simpa using hterm_nonneg (M + 1 + m))
  have hsum_a_tail :
      Summable (fun m : ℕ => (1 : ℝ) / weighted_window d w a (M + 1 + m)) := by
    have hinj : Function.Injective (fun m : ℕ => M + 1 + m) := by
      intro x y hxy
      exact Nat.add_left_cancel hxy
    simpa [Function.comp_def] using hsum_a.comp_injective hinj
  have hsum_beta_tail :
      Summable (fun m : ℕ => (1 : ℝ) / weighted_window d w beta (M + 1 + m)) := by
    have hinj : Function.Injective (fun m : ℕ => M + 1 + m) := by
      intro x y hxy
      exact Nat.add_left_cancel hxy
    have hsum_beta : Summable (fun n : ℕ => (1 : ℝ) / weighted_window d w beta n) := by
      simpa [one_div] using hsum
    simpa [Function.comp_def] using hsum_beta.comp_injective hinj
  have htail_le :
      weighted_tail d w a (fun _ : ℕ => 1) M ≤
        weighted_tail d w beta (fun _ : ℕ => 1) M := by
    rw [weighted_tail, weighted_tail]
    exact Summable.tsum_le_tsum (fun m : ℕ => by simpa using hterm_le (M + 1 + m))
      (by simpa using hsum_a_tail) (by simpa using hsum_beta_tail)
  exact ⟨htail_a_nonneg, htail_le⟩

@[blueprint "lem:negative-infinite-prefix-selection"
  (statement := /-- Let $A_N:\mathbb N\to\mathbb N$ be a sequence of positive integer
    sequences whose $n$th coordinates all lie in the finite interval
    $[\beta_n,\gamma_n]$. Then there is a sequence $a:\mathbb N\to\mathbb N$ with
    $\beta_n\le a_n\le\gamma_n$ for every $n$ such that, for every finite prefix length
    $K$, infinitely many indices $N$ satisfy $A_N(n)=a_n$ for all $n<K$. -/)
  (proof := /-- For each prefix length $K$, map $N$ to the tuple
    $(A_N(0),\ldots,A_N(K-1))$, viewed as an element of the finite product
    $\prod_{i<K}\operatorname{Fin}(\gamma_i+1)$. The infinite pigeonhole principle gives
    a bounded prefix occurring infinitely often. These infinitely recurring prefixes form
    a finitely branching tree under restriction. Konig's infinity lemma produces a
    compatible chain of prefixes, and reading off the $n$th coordinate of the prefix of
    length $n+1$ gives the required sequence $a$. -/)
  (title := /-- Diagonal selection of bounded integer prefixes -/)
  (latexEnv := "lemma")]
lemma negative_infinite_prefix_selection
    {beta gamma : ℕ → ℕ} (A : ℕ → ℕ → ℕ)
    (hbounds : ∀ N n : ℕ, beta n ≤ A N n ∧ A N n ≤ gamma n) :
    ∃ a : ℕ → ℕ,
      (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
      ∀ K : ℕ, {N : ℕ | ∀ n : ℕ, n < K → A N n = a n}.Infinite := by
  classical
  let α : ℕ → Type := fun K : ℕ =>
    {p : Fin K → ℕ //
      (∀ i : Fin K, beta i.val ≤ p i ∧ p i ≤ gamma i.val) ∧
      {N : ℕ | ∀ i : Fin K, A N i.val = p i}.Infinite}
  have hexists_prefix : ∀ K : ℕ, Nonempty (α K) := by
    intro K
    let F : Type := (i : Fin K) → Fin (gamma i.val + 1)
    let enc : ℕ → F := fun N i =>
      ⟨A N i.val, Nat.lt_succ_of_le ((hbounds N i.val).2)⟩
    haveI : Finite F := inferInstance
    rcases Finite.exists_infinite_fiber enc with ⟨q, hq_inf_type⟩
    have hq_inf : ({N : ℕ | enc N = q}).Infinite := by
      simpa [enc] using (Set.infinite_coe_iff.mp hq_inf_type)
    have hq_nonempty : ({N : ℕ | enc N = q}).Nonempty := hq_inf.nonempty
    rcases hq_nonempty with ⟨N0, hN0⟩
    refine ⟨⟨fun i : Fin K => (q i).val, ?_, ?_⟩⟩
    · intro i
      have hval : A N0 i.val = (q i).val := by
        have hfun := congr_fun hN0 i
        exact congr_arg Fin.val hfun
      constructor
      · simpa [hval] using (hbounds N0 i.val).1
      · simpa [hval] using (hbounds N0 i.val).2
    · refine hq_inf.mono ?_
      intro N hN i
      have hfun := congr_fun hN i
      exact congr_arg Fin.val hfun
  have hfinite_alpha : ∀ K : ℕ, Finite (α K) := by
    intro K
    let F : Type := (i : Fin K) → Fin (gamma i.val + 1)
    let encp : α K → F := fun p i =>
      ⟨p.1 i, Nat.lt_succ_of_le ((p.2.1 i).2)⟩
    haveI : Finite F := inferInstance
    exact Finite.of_injective encp (by
      intro p q hpq
      apply Subtype.ext
      funext i
      have hfun := congr_fun hpq i
      exact congr_arg Fin.val hfun)
  let π : {i j : ℕ} → i ≤ j → α j → α i := fun {i j} hij p => by
    refine ⟨fun k : Fin i => p.1 ⟨k.val, lt_of_lt_of_le k.isLt hij⟩, ?_, ?_⟩
    · intro k
      exact p.2.1 ⟨k.val, lt_of_lt_of_le k.isLt hij⟩
    · refine p.2.2.mono ?_
      intro N hN k
      exact hN ⟨k.val, lt_of_lt_of_le k.isLt hij⟩
  have hπ_refl : ∀ ⦃i⦄ (p : α i), π (le_refl i) p = p := by
    intro i p
    apply Subtype.ext
    funext k
    simp [π]
  have hπ_trans :
      ∀ ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k) (p : α k),
        π hij (π hjk p) = π (hij.trans hjk) p := by
    intro i j k hij hjk p
    apply Subtype.ext
    funext t
    simp [π]
  have hfinite_fiber :
      ∀ i (p : α i), {q : α (i + 1) | π (Nat.le_add_right i 1) q = p}.Finite := by
    intro i p
    haveI : Finite (α (i + 1)) := hfinite_alpha (i + 1)
    exact Set.toFinite _
  haveI : Finite (α 0) := hfinite_alpha 0
  haveI : ∀ i : ℕ, Nonempty (α i) := hexists_prefix
  rcases exists_seq_forall_proj_of_forall_finite (α := α) π hπ_refl hπ_trans hfinite_fiber with
    ⟨pref, hpref⟩
  let a : ℕ → ℕ := fun n : ℕ => (pref (n + 1)).1 ⟨n, Nat.lt_succ_self n⟩
  refine ⟨a, ?_, ?_⟩
  · intro n
    exact (pref (n + 1)).2.1 ⟨n, Nat.lt_succ_self n⟩
  · intro K
    refine (pref K).2.2.mono ?_
    intro N hN n hn
    have hnle : n + 1 ≤ K := by omega
    have hproj_eq : π hnle (pref K) = pref (n + 1) := hpref hnle
    have hprefval : (pref K).1 ⟨n, hn⟩ = a n := by
      have hcoord := congr_arg (fun p : α (n + 1) => p.1 ⟨n, Nat.lt_succ_self n⟩) hproj_eq
      simpa [π, a] using hcoord
    exact (hN ⟨n, hn⟩).trans hprefval

@[blueprint "lem:negative-compatible-realization"
  (statement := /-- Let $d$ be positive, let
    $w:\operatorname{Fin}(d)\to\mathbb N$ have positive last weight, and let
    $\beta,\gamma:\mathbb N\to\mathbb N$ be an admissible pair. Assume that
    $\sum_n(\operatorname{weighted\_window}_{d,w}(\beta,n))^{-1}$ is summable, that
    $\beta_n/\gamma_n\to0$, and that the negative condition term tends to infinity. Let
    $I:\mathbb N\to\mathcal P(\mathbb R)$ be nested, suppose that its members are closed
    real intervals with a common positive lower bound for their lengths, and suppose that
    every $z\in I_N$ lies in the level-$N$ negative completion interval of some positive
    integer sequence $a$ satisfying $\beta_n\le a_n\le\gamma_n$ for every $n$. Then there
    exist real numbers $x<y$ such that every $z\in[x,y]$ is equal to the all-ones weighted
    series of a positive integer sequence $a$ satisfying $\beta_n\le a_n\le\gamma_n$ for
    every $n$. -/)
  (proof := /-- Apply \cref{lem:negative-nested-interval-extraction} to obtain real
    numbers $x<y$ such that every $z\in[x,y]$ belongs to every $I_N$. Fix such a $z$ and,
    for each $N$, choose an admissible witness sequence $A_N$ whose level-$N$ negative
    completion interval contains $z$. By \cref{lem:negative-infinite-prefix-selection},
    there is an admissible sequence $a$ such that every finite prefix of $a$ agrees with
    infinitely many of the sequences $A_N$. The comparison lemma
    \cref{lem:negative-tail-le-lower-tail} gives summability of the all-ones weighted
    series for $a$ and bounds all admissible tails by the lower $\beta$-tail; the latter
    tends to zero by the standard tail theorem for summable series. For a large prefix
    length $M$, choose a level $N$ whose witness agrees with $a$ below $M+d$. Then
    \cref{lem:negative-window-eq-of-agree-below} identifies the two partial sums through
    $M$, while \cref{lem:negative-finite-tail-le-weighted-tail} bounds the remaining
    finite tail from $M+1$ to $N$ by the small lower tail. Since $z$ lies in the level-$N$
    interval from \cref{def:negative-completion-interval}, the partial sums of $a$ have
    arbitrarily far terms arbitrarily close to $z$. Summability then forces the sum in
    \cref{def:weighted-series} to equal $z$. -/)
  (title := /-- Realization from compatible negative completion intervals -/)
  (latexEnv := "lemma")]
lemma negative_compatible_realization
    {d : ℕ} {w : Fin d → ℕ} {beta gamma : ℕ → ℕ}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : ℕ => (weighted_window d w beta n)⁻¹))
    (hsep : Filter.Tendsto
      (fun n : ℕ => (beta n : ℝ) / (gamma n : ℝ)) Filter.atTop (𝓝 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (I : ℕ → Set ℝ)
    (hwidth : ∃ rho : ℝ, 0 < rho ∧
      ∀ N : ℕ, ∃ x y : ℝ, x + rho ≤ y ∧ I N = Set.Icc x y)
    (hnested : ∀ N : ℕ, I (N + 1) ⊆ I N)
    (hlevel : ∀ N : ℕ, ∀ z : ℝ, z ∈ I N →
      ∃ a : ℕ → ℕ,
        positive_nat_seq a ∧
        (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
        z ∈ negative_completion_interval d w beta gamma N a) :
    ∃ x y : ℝ,
      x < y ∧
      ∀ z : ℝ, x ≤ z → z ≤ y →
        ∃ a : ℕ → ℕ,
          positive_nat_seq a ∧
          (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
          weighted_series d w a (fun _ : ℕ => 1) = z := by
  classical
  rcases negative_nested_interval_extraction I hwidth hnested with ⟨x, y, hxy, hIxy⟩
  refine ⟨x, y, hxy, ?_⟩
  intro z hzx hzy
  have hzI : ∀ N : ℕ, z ∈ I N := fun N : ℕ => hIxy z hzx hzy N
  have hlevel_z :
      ∀ N : ℕ,
        ∃ a : ℕ → ℕ,
          positive_nat_seq a ∧
          (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
          z ∈ negative_completion_interval d w beta gamma N a :=
    fun N : ℕ => hlevel N z (hzI N)
  let A : ℕ → ℕ → ℕ := fun N : ℕ => Classical.choose (hlevel_z N)
  have hA_spec :
      ∀ N : ℕ,
        positive_nat_seq (A N) ∧
        (∀ n : ℕ, beta n ≤ A N n ∧ A N n ≤ gamma n) ∧
        z ∈ negative_completion_interval d w beta gamma N (A N) := by
    intro N
    dsimp [A]
    exact Classical.choose_spec (hlevel_z N)
  have hA_bounds : ∀ N n : ℕ, beta n ≤ A N n ∧ A N n ≤ gamma n := by
    intro N n
    exact (hA_spec N).2.1 n
  rcases negative_infinite_prefix_selection (A := A) hA_bounds with
    ⟨a, ha_bounds, ha_prefix_inf⟩
  have ha_pos : positive_nat_seq a := by
    intro n
    exact lt_of_lt_of_le (hadm.1 n) (ha_bounds n).1
  have htail_a_info :=
    negative_tail_le_lower_tail (d := d) (w := w) (beta := beta) (a := a)
      hadm.1 ha_pos (fun n : ℕ => (ha_bounds n).1) hsum
  have hsum_a : Summable (fun n : ℕ => (1 : ℝ) / weighted_window d w a n) :=
    htail_a_info.1
  have htail_beta_info :=
    negative_tail_le_lower_tail (d := d) (w := w) (beta := beta) (a := beta)
      hadm.1 hadm.1 (fun n : ℕ => le_rfl) hsum
  have htail_beta_nonneg :
      ∀ M : ℕ, 0 ≤ weighted_tail d w beta (fun _ : ℕ => 1) M :=
    fun M : ℕ => (htail_beta_info.2 M).1
  have hgood :
      ∀ epsilon : ℝ, 0 < epsilon → ∀ R : ℕ,
        ∃ M : ℕ,
          R ≤ M + 1 ∧
          |(∑ n ∈ Finset.range (M + 1), (1 : ℝ) / weighted_window d w a n) - z| <
            epsilon := by
    intro epsilon hepsilon R
    have hhalf : 0 < epsilon / 2 := by linarith
    let f : ℕ → ℝ := fun n : ℕ => (weighted_window d w beta n)⁻¹
    have hlim : Filter.Tendsto (fun i : ℕ => ∑' k : ℕ, f (k + i)) Filter.atTop (𝓝 0) := by
      simpa [f] using tendsto_sum_nat_add f
    have hsmall_eventually :
        ∀ᶠ i in Filter.atTop, ‖∑' k : ℕ, f (k + i)‖ < epsilon / 2 :=
      (NormedAddCommGroup.tendsto_nhds_zero.mp hlim) (epsilon / 2) hhalf
    rcases Filter.eventually_atTop.1 hsmall_eventually with ⟨B, hB⟩
    let M : ℕ := max R B
    have hRle : R ≤ M + 1 := by
      exact (le_max_left R B).trans (Nat.le_succ M)
    have hBleM1 : B ≤ M + 1 := by
      exact (le_max_right R B).trans (Nat.le_succ M)
    have hsmallM : ‖∑' k : ℕ, f (k + (M + 1))‖ < epsilon / 2 :=
      hB (M + 1) hBleM1
    have htail_beta_M_abs : |weighted_tail d w beta (fun _ : ℕ => 1) M| < epsilon / 2 := by
      simpa [f, weighted_tail, Real.norm_eq_abs, one_div, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using hsmallM
    have htail_beta_M_lt : weighted_tail d w beta (fun _ : ℕ => 1) M < epsilon / 2 := by
      simpa [abs_of_nonneg (htail_beta_nonneg M)] using htail_beta_M_abs
    rcases (ha_prefix_inf (M + d)).exists_gt (max M B) with ⟨N, hNprefix, hNgt⟩
    have hMleN : M ≤ N := by
      exact le_of_lt ((le_max_left M B).trans_lt hNgt)
    have hBleN1 : B ≤ N + 1 := by
      exact ((le_max_right M B).trans (le_of_lt hNgt)).trans (Nat.le_succ N)
    have hsmallN : ‖∑' k : ℕ, f (k + (N + 1))‖ < epsilon / 2 :=
      hB (N + 1) hBleN1
    have htail_beta_N_abs : |weighted_tail d w beta (fun _ : ℕ => 1) N| < epsilon / 2 := by
      simpa [f, weighted_tail, Real.norm_eq_abs, one_div, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using hsmallN
    have htail_beta_N_lt : weighted_tail d w beta (fun _ : ℕ => 1) N < epsilon / 2 := by
      simpa [abs_of_nonneg (htail_beta_nonneg N)] using htail_beta_N_abs
    have hpartial_prefix :
        (∑ n ∈ Finset.range (M + 1), (1 : ℝ) / weighted_window d w a n) =
          ∑ n ∈ Finset.range (M + 1), (1 : ℝ) / weighted_window d w (A N) n := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnlt : n < M + 1 := Finset.mem_range.mp hn
      have hnd : n + d ≤ M + d := by omega
      have hwindow_eq : weighted_window d w a n = weighted_window d w (A N) n :=
        negative_window_eq_of_agree_below (d := d) (w := w) (u := a) (v := A N)
          (N := M + d) (n := n) (fun k hk => (hNprefix k hk).symm) hnd
      rw [hwindow_eq]
    have hsplit :
        (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w (A N) n) =
          (∑ n ∈ Finset.range (M + 1), (1 : ℝ) / weighted_window d w (A N) n) +
            ∑ n ∈ Finset.Ico (M + 1) (N + 1),
              (1 : ℝ) / weighted_window d w (A N) n := by
      exact (Finset.sum_range_add_sum_Ico
        (fun n : ℕ => (1 : ℝ) / weighted_window d w (A N) n)
        (by omega : M + 1 ≤ N + 1)).symm
    have hwin_AN_pos : ∀ n : ℕ, 0 < weighted_window d w (A N) n := by
      intro n
      unfold weighted_window
      refine Finset.prod_pos ?_
      intro j hj
      have hpos : 0 < ((A N) (n + j.val) : ℝ) := by
        exact_mod_cast (hA_spec N).1 (n + j.val)
      exact pow_pos hpos (w j)
    have hfinite_nonneg :
        0 ≤ ∑ n ∈ Finset.Ico (M + 1) (N + 1),
          (1 : ℝ) / weighted_window d w (A N) n := by
      refine Finset.sum_nonneg ?_
      intro n hn
      exact div_nonneg zero_le_one (le_of_lt (hwin_AN_pos n))
    have hfinite_le_tail :
        (∑ n ∈ Finset.Ico (M + 1) (N + 1),
            (1 : ℝ) / weighted_window d w (A N) n) ≤
          weighted_tail d w (A N) (fun _ : ℕ => 1) M := by
      simpa using
        negative_finite_tail_le_weighted_tail (d := d) (w := w) (beta := beta)
          (a := A N) hadm.1 (hA_spec N).1
          (fun n : ℕ => ((hA_spec N).2.1 n).1) hsum M N
    have htail_AN_info :=
      negative_tail_le_lower_tail (d := d) (w := w) (beta := beta) (a := A N)
        hadm.1 (hA_spec N).1 (fun n : ℕ => ((hA_spec N).2.1 n).1) hsum
    have hfinite_lt :
        (∑ n ∈ Finset.Ico (M + 1) (N + 1),
            (1 : ℝ) / weighted_window d w (A N) n) < epsilon / 2 := by
      exact lt_of_le_of_lt (hfinite_le_tail.trans ((htail_AN_info.2 M).2)) htail_beta_M_lt
    have hzmem :
        z ∈ Set.Icc
          (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w (A N) n)
          ((∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w (A N) n) +
            weighted_tail d w beta (fun _ : ℕ => 1) N) := by
      simpa [negative_completion_interval] using (hA_spec N).2.2
    have hpartial_le_z :
        (∑ n ∈ Finset.range (M + 1), (1 : ℝ) / weighted_window d w a n) ≤ z := by
      calc
        (∑ n ∈ Finset.range (M + 1), (1 : ℝ) / weighted_window d w a n) =
            ∑ n ∈ Finset.range (M + 1), (1 : ℝ) / weighted_window d w (A N) n := hpartial_prefix
        _ ≤ (∑ n ∈ Finset.range (M + 1), (1 : ℝ) / weighted_window d w (A N) n) +
              ∑ n ∈ Finset.Ico (M + 1) (N + 1),
                (1 : ℝ) / weighted_window d w (A N) n := le_add_of_nonneg_right hfinite_nonneg
        _ = ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w (A N) n := hsplit.symm
        _ ≤ z := hzmem.1
    have hz_upper :
        z ≤
          (∑ n ∈ Finset.range (M + 1), (1 : ℝ) / weighted_window d w a n) +
            (∑ n ∈ Finset.Ico (M + 1) (N + 1),
              (1 : ℝ) / weighted_window d w (A N) n) +
            weighted_tail d w beta (fun _ : ℕ => 1) N := by
      calc
        z ≤ (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w (A N) n) +
              weighted_tail d w beta (fun _ : ℕ => 1) N := hzmem.2
        _ = ((∑ n ∈ Finset.range (M + 1), (1 : ℝ) / weighted_window d w (A N) n) +
              ∑ n ∈ Finset.Ico (M + 1) (N + 1),
                (1 : ℝ) / weighted_window d w (A N) n) +
              weighted_tail d w beta (fun _ : ℕ => 1) N := by rw [hsplit]
        _ = (∑ n ∈ Finset.range (M + 1), (1 : ℝ) / weighted_window d w a n) +
              (∑ n ∈ Finset.Ico (M + 1) (N + 1),
                (1 : ℝ) / weighted_window d w (A N) n) +
              weighted_tail d w beta (fun _ : ℕ => 1) N := by rw [hpartial_prefix]
    have habs :
        |(∑ n ∈ Finset.range (M + 1), (1 : ℝ) / weighted_window d w a n) - z| <
          epsilon := by
      rw [abs_of_nonpos]
      · linarith
      · exact sub_nonpos.mpr hpartial_le_z
    exact ⟨M, hRle, habs⟩
  have htsum_eq : (∑' n : ℕ, (1 : ℝ) / weighted_window d w a n) = z := by
    apply eq_of_abs_sub_lt_all
    intro epsilon hepsilon
    have hhalf : 0 < epsilon / 2 := by linarith
    let s : ℝ := ∑' n : ℕ, (1 : ℝ) / weighted_window d w a n
    have hconv :
        Filter.Tendsto
          (fun R : ℕ => ∑ n ∈ Finset.range R, (1 : ℝ) / weighted_window d w a n)
          Filter.atTop (𝓝 s) := by
      simpa [s] using Summable.tendsto_sum_tsum_nat hsum_a
    have hconv_zero :
        Filter.Tendsto
          (fun R : ℕ =>
            (∑ n ∈ Finset.range R, (1 : ℝ) / weighted_window d w a n) - s)
          Filter.atTop (𝓝 0) := by
      have hconst : Filter.Tendsto (fun _ : ℕ => s) Filter.atTop (𝓝 s) :=
        tendsto_const_nhds
      simpa using hconv.sub hconst
    have hconv_eventually :
        ∀ᶠ R in Filter.atTop,
          ‖(∑ n ∈ Finset.range R, (1 : ℝ) / weighted_window d w a n) - s‖ <
            epsilon / 2 :=
      (NormedAddCommGroup.tendsto_nhds_zero.mp hconv_zero) (epsilon / 2) hhalf
    rcases Filter.eventually_atTop.1 hconv_eventually with ⟨R, hR⟩
    rcases hgood (epsilon / 2) hhalf R with ⟨M, hRM, hMgood⟩
    have hconvM :
        |(∑ n ∈ Finset.range (M + 1), (1 : ℝ) / weighted_window d w a n) - s| <
          epsilon / 2 := by
      have hsmall := hR (M + 1) hRM
      simpa [Real.norm_eq_abs] using hsmall
    have hsM :
        |s - (∑ n ∈ Finset.range (M + 1), (1 : ℝ) / weighted_window d w a n)| <
          epsilon / 2 := by
      simpa [abs_sub_comm] using hconvM
    calc
      |s - z| ≤
          |s - (∑ n ∈ Finset.range (M + 1), (1 : ℝ) / weighted_window d w a n)| +
            |(∑ n ∈ Finset.range (M + 1), (1 : ℝ) / weighted_window d w a n) - z| :=
        abs_sub_le s (∑ n ∈ Finset.range (M + 1), (1 : ℝ) / weighted_window d w a n) z
      _ < epsilon := by linarith
  refine ⟨a, ha_pos, ha_bounds, ?_⟩
  simpa [weighted_series] using htsum_eq

@[blueprint "lem:negative-interval-overlap-nesting"
  (statement := /-- Let $d\in\mathbb N$ satisfy $0<d$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$ satisfy \cref{def:last-weight-positive}, and
    let $\beta,\gamma:\mathbb N\to\mathbb N$ satisfy \cref{def:interval-admissible}.
    Assume that $\sum_n (\operatorname{weighted\_window}(d,w,\beta,n))^{-1}$ is
    summable, that $(\beta_n:\mathbb R)/(\gamma_n:\mathbb R)\to0$, and that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to+\infty$. Then
    there exist real numbers $x,y$ with $x<y$ such that, for every real number $z$ with
    $x\le z\le y$, there is a positive integer sequence $a:\mathbb N\to\mathbb N$
    satisfying $\beta_n\le a_n\le\gamma_n$ for every $n$ and
    $\operatorname{weighted\_series}(d,w,a,1)=z$. -/)
  (proof := /-- Apply \cref{lem:negative-completion-interval-overlap} to the admissible
    interval data. It supplies a nested family of finite-level completion intervals with a
    common positive lower bound for their lengths, and it records that each point of each
    finite-level interval lies in a completion cylinder for an admissible positive
    sequence. Then \cref{lem:negative-compatible-realization} converts this nested
    finite-level data into a genuine nondegenerate interval $[x,y]$ of completed all-ones
    weighted sums. The resulting endpoints satisfy $x<y$, and every $z\in[x,y]$ is
    represented by a positive integer sequence $a_n$ satisfying
    $\beta_n\le a_n\le\gamma_n$ for all $n$, with weighted series exactly equal to $z$. -/)
  (title := /-- Overlap and nesting for negative intervals -/)
  (latexEnv := "lemma")]
lemma negative_interval_overlap_nesting
    {d : ℕ} {w : Fin d → ℕ} {beta gamma : ℕ → ℕ}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : ℕ => (weighted_window d w beta n)⁻¹))
    (hsep : Filter.Tendsto
      (fun n : ℕ => (beta n : ℝ) / (gamma n : ℝ)) Filter.atTop (𝓝 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop) :
    ∃ x y : ℝ,
      x < y ∧
      ∀ z : ℝ, x ≤ z → z ≤ y →
        ∃ a : ℕ → ℕ,
          positive_nat_seq a ∧
          (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
          weighted_series d w a (fun _ : ℕ => 1) = z := by
  rcases negative_completion_interval_overlap (d := d) (w := w) (beta := beta)
      (gamma := gamma) hd hlast hadm hsum hsep hcond with
    ⟨I, hwidth, hnested, hlevel⟩
  exact negative_compatible_realization (d := d) (w := w) (beta := beta)
    (gamma := gamma) hd hlast hadm hsum hsep hcond I hwidth hnested hlevel

@[blueprint "lem:negative-interval-compatible-witness"
  (statement := /-- Let $d\in\mathbb N$ satisfy $0<d$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$ have positive last weight, and let
    $\beta,\gamma:\mathbb N\to\mathbb N$ satisfy
    $\operatorname{interval\_admissible}(\beta,\gamma)$. Assume that
    $\sum_n (\operatorname{weighted\_window}(d,w,\beta,n))^{-1}$ is summable, that
    $(\beta_n:\mathbb R)/(\gamma_n:\mathbb R)$ tends to $0$, and that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)$ tends to $+\infty$.
    Then there is a positive integer sequence $a:\mathbb N\to\mathbb N$ such that
    $\beta_n\le a_n\le\gamma_n$ for every $n$, and the all-ones weighted series attached
    to $(d,w,a)$ is a rational real number. -/)
  (proof := /-- By \cref{lem:negative-interval-overlap-nesting}, the attainable completed
    sums contain a genuine real interval $[x,y]$ with $x<y$. The density statement
    \cref{lem:intervals-contain-rational} gives a rational number $q$ with $x<q<y$.
    Applying the realization part of \cref{lem:negative-interval-overlap-nesting} to
    $z=q$ produces a positive integer sequence $a_n\in[\beta_n,\gamma_n]$ whose
    all-ones weighted series equals $q$ as a real number. This equality is exactly the
    assertion that the weighted series is rational in the sense of \cref{def:rational-real}. -/)
  (title := /-- Compatible rational witness for negative intervals -/)
  (latexEnv := "lemma")]
lemma negative_interval_compatible_witness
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
  rcases negative_interval_overlap_nesting (d := d) (w := w) (beta := beta)
      (gamma := gamma) hd hlast hadm hsum hsep hcond with
    ⟨x, y, hxy, hrealize⟩
  rcases intervals_contain_rational hxy with ⟨q, hxq, hqy⟩
  rcases hrealize (q : ℝ) (le_of_lt hxq) (le_of_lt hqy) with
    ⟨a, hpos, hbounds, hseries⟩
  refine ⟨a, hpos, hbounds, ?_⟩
  exact ⟨q, hseries.symm⟩

@[blueprint "lem:negative-interval-selection-source"
  (statement := /-- Let $d\in\mathbb N$ satisfy $0<d$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$ satisfy
    $\operatorname{last\_weight\_positive}(d,w)$, and let
    $\beta,\gamma:\mathbb N\to\mathbb N$ satisfy
    $\operatorname{interval\_admissible}(\beta,\gamma)$. Assume that
    $\sum_{n=0}^{\infty}\operatorname{weighted\_window}(d,w,\beta,n)^{-1}$ is
    summable, that $(\beta_n:\mathbb R)/(\gamma_n:\mathbb R)$ tends to $0$, and that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)$ tends to $+\infty$.
    Then there exists $a:\mathbb N\to\mathbb N$ such that
    $\operatorname{positive\_nat\_seq}(a)$, $\beta_n\le a_n\le\gamma_n$ for every
    $n\in\mathbb N$, and the weighted series attached to $a$ with numerator sequence
    constantly equal to $1$ is a rational real number. -/)
  (proof := /-- The compatible-witness theorem
    \cref{lem:negative-interval-compatible-witness} applies to exactly the present
    admissibility, summability, separation, and negative-growth hypotheses. It supplies a
    positive integer sequence inside the prescribed intervals whose all-ones weighted
    series is a rational real number, which is precisely the claimed conclusion. -/)
  (title := /-- Source interval selection for rational weighted sums -/)
  (latexEnv := "lemma")]
lemma negative_interval_selection_source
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
  exact negative_interval_compatible_witness (d := d) (w := w) (beta := beta)
    (gamma := gamma) hd hlast hadm hsum hsep hcond

@[blueprint "lem:negative-interval-construction"
  (statement := /-- Let $d\in\mathbb N$ with $0<d$, let $w:\operatorname{Fin}(d)\to\mathbb N$
    satisfy $\operatorname{last\_weight\_positive}(d,w)$, and let
    $\beta,\gamma:\mathbb N\to\mathbb N$ satisfy
    $\operatorname{interval\_admissible}(\beta,\gamma)$. Assume that
    $\sum_{n=0}^{\infty}\operatorname{weighted\_window}(d,w,\beta,n)^{-1}$ is
    summable, that $(\beta_n:\mathbb R)/(\gamma_n:\mathbb R)$ tends to $0$, and that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)$ tends to $+\infty$.
    Then there exists $a:\mathbb N\to\mathbb N$ such that
    $\operatorname{positive\_nat\_seq}(a)$, $\beta_n\le a_n\le\gamma_n$ for every
    $n\in\mathbb N$, and the weighted series attached to $a$ with numerator sequence
    constantly equal to $1$ is a rational real number. -/)
  (proof := /-- The source interval-selection theorem
    \cref{lem:negative-interval-selection-source} has exactly the present admissibility,
    summability, separation, and negative-condition hypotheses. Applying it gives a positive
    sequence inside the prescribed intervals whose all-ones weighted series is a rational
    real number. -/)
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
  exact negative_interval_selection_source (d := d) (w := w) (beta := beta)
    (gamma := gamma) hd hlast hadm hsum hsep hcond

@[blueprint "def:sharp-lower-floor-bound"
  (statement := /-- For a real base $\psi$ and a real number $C>1$, the lower sharp floor
    bound is
    \[
      \beta_n=\left\lfloor C^{\psi^n+n^2+1}\right\rfloor.
    \]
    It is the lower endpoint used in the sharp rationality construction. -/)
  (title := /-- Lower floor bound for the sharp construction -/)
  (latexEnv := "definition")]
noncomputable def sharp_lower_floor_bound (psi C : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (C ^ (psi ^ n + (n : ℝ) ^ 2 + 1))

@[blueprint "def:sharp-upper-floor-bound"
  (statement := /-- For a real base $\psi$ and a real number $C>1$, the upper sharp floor
    bound is
    \[
      \gamma_n=\left\lfloor C^{\psi^n+n^2+n+1}\right\rfloor.
    \]
    The final $+1$ is the zero-indexed form of the source's positive-indexed upper exponent
    and ensures that the upper endpoint dominates the lower endpoint at every Lean index. -/)
  (title := /-- Upper floor bound for the sharp construction -/)
  (latexEnv := "definition")]
noncomputable def sharp_upper_floor_bound (psi C : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (C ^ (psi ^ n + (n : ℝ) ^ 2 + (n : ℝ) + 1))

@[blueprint "lem:sharp-floor-bounds-basic"
  (statement := /-- Let $d\ge2$, let $\psi$ be the sharp base for $d$, and let $C>1$.
    The explicit lower and upper floor bounds
    \cref{def:sharp-lower-floor-bound, def:sharp-upper-floor-bound} are positive,
    non-decreasing, and satisfy $\beta_n\le\gamma_n$ for every $n$. -/)
  (proof := /-- By \cref{def:is-sharp-base}, $\psi>1$, so $0\le\psi$ and
    $1\le\psi$. For each $n$, the exponents in
    \cref{def:sharp-lower-floor-bound, def:sharp-upper-floor-bound} are non-negative,
    because they are sums of $\psi^n$, a square, non-negative index terms, and $1$.
    Since $C>1$, we have $1\le C$, so the corresponding real powers are at least $1$;
    their natural floors are therefore positive in the sense of
    \cref{def:positive-nat-seq}. If $n\le m$, then $\psi^n\le\psi^m$, $n^2\le m^2$, and
    $n\le m$, so the lower and upper exponents are each non-decreasing. Monotonicity of
    $x\mapsto C^x$ for $C\ge1$ and monotonicity of the natural floor then give
    monotonicity of both floor-bound sequences. Finally, the upper exponent is the lower
    exponent plus $n\ge0$, so the lower floor is at most the upper floor at every index.
    Together with \cref{def:sharp-lower-floor-bound, def:sharp-upper-floor-bound}, these
    are exactly the conjuncts of \cref{def:interval-admissible}. -/)
  (title := /-- Basic admissibility of the sharp floor bounds -/)
  (latexEnv := "lemma")]
lemma sharp_floor_bounds_basic
    {d : ℕ} {psi C : ℝ}
    (hd : 2 ≤ d)
    (hpsi : is_sharp_base d psi)
    (hC : 1 < C) :
    interval_admissible (sharp_lower_floor_bound psi C) (sharp_upper_floor_bound psi C) := by
  rcases hpsi with ⟨hpsi_gt, _, _⟩
  have hC_ge : 1 ≤ C := le_of_lt hC
  have hpsi_ge : 1 ≤ psi := le_of_lt hpsi_gt
  have hpsi_nonneg : 0 ≤ psi := le_trans zero_le_one hpsi_ge
  unfold interval_admissible positive_nat_seq sharp_lower_floor_bound sharp_upper_floor_bound
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    apply Nat.le_floor
    have hpow_nonneg : 0 ≤ psi ^ n := pow_nonneg hpsi_nonneg n
    have hsquare_nonneg : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
    have hexp_nonneg : 0 ≤ psi ^ n + (n : ℝ) ^ 2 + 1 := by nlinarith
    simpa using Real.one_le_rpow hC_ge hexp_nonneg
  · intro n
    apply Nat.le_floor
    have hpow_nonneg : 0 ≤ psi ^ n := pow_nonneg hpsi_nonneg n
    have hsquare_nonneg : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
    have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hexp_nonneg : 0 ≤ psi ^ n + (n : ℝ) ^ 2 + (n : ℝ) + 1 := by nlinarith
    simpa using Real.one_le_rpow hC_ge hexp_nonneg
  · intro n m hnm
    apply Nat.floor_le_floor
    apply (Real.monotone_rpow_of_base_ge_one hC_ge)
    have hpow_le : psi ^ n ≤ psi ^ m := pow_le_pow_right₀ hpsi_ge hnm
    have hnm_real : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    have hsquare_le : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith [sq_nonneg ((m : ℝ) - (n : ℝ))]
    nlinarith
  · intro n m hnm
    apply Nat.floor_le_floor
    apply (Real.monotone_rpow_of_base_ge_one hC_ge)
    have hpow_le : psi ^ n ≤ psi ^ m := pow_le_pow_right₀ hpsi_ge hnm
    have hnm_real : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    have hsquare_le : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith [sq_nonneg ((m : ℝ) - (n : ℝ))]
    nlinarith
  · intro n
    apply Nat.floor_le_floor
    apply (Real.monotone_rpow_of_base_ge_one hC_ge)
    have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith

@[blueprint "lem:sharp-floor-bounds-summable-window-ge-two-pow-eventually"
  (statement := /-- Let $d\ge2$, let $\psi$ be the sharp base for $d$, and let $C>1$.
    For all sufficiently large $n$, the all-ones weighted window formed from the lower
    sharp floor bound is at least $2^n$. -/)
  (proof := /-- By \cref{def:is-sharp-base}, one has $\psi>1$. Hence the standard
    exponential-growth comparison gives
    $(\log_C2)n\le \psi^n$ for all sufficiently large $n$. Monotonicity of the map
    $x\mapsto C^x$ then gives $2^n\le C^{\psi^n}$, and the additional non-negative
    exponent $n^2+1$ only increases this upper power. Thus
    \cref{def:sharp-lower-floor-bound} is at least $2^n$ for all sufficiently large
    $n$. The positivity part of \cref{lem:sharp-floor-bounds-basic} shows that every
    other factor in the all-ones product is at least $1$, so
    \cref{def:weighted-window} is at least its first factor. -/)
  (title := /-- Eventual geometric lower bound for sharp windows -/)
  (latexEnv := "lemma")]
lemma sharp_floor_bounds_summable_window_ge_two_pow_eventually
    {d : ℕ} {psi C : ℝ}
    (hd : 2 ≤ d)
    (hpsi : is_sharp_base d psi)
    (hC : 1 < C) :
    ∀ᶠ n in Filter.atTop,
      (2 : ℝ) ^ n ≤
        weighted_window d (fun _ : Fin d => 1) (sharp_lower_floor_bound psi C) n := by
  have hpsi_gt : 1 < psi := hpsi.1
  have hpsi_pos : 0 < psi := zero_lt_one.trans hpsi_gt
  have hC_pos : 0 < C := zero_lt_one.trans hC
  have hC_ge : 1 ≤ C := le_of_lt hC
  have hd_pos : 0 < d := lt_of_lt_of_le (by norm_num : 0 < 2) hd
  let i0 : Fin d := ⟨0, hd_pos⟩
  have hbeta_pos : positive_nat_seq (sharp_lower_floor_bound psi C) :=
    (sharp_floor_bounds_basic hd hpsi hC).1
  have hsmall :=
    (isLittleO_coe_const_pow_of_one_lt (R := ℝ) hpsi_gt).const_mul_left (Real.logb C 2)
  have hevent := hsmall.eventuallyLE
  filter_upwards [hevent] with n hn
  have hpsi_pow_nonneg : 0 ≤ psi ^ n := pow_nonneg (le_of_lt hpsi_pos) n
  have hlog_le : Real.logb C 2 * (n : ℝ) ≤ psi ^ n := by
    have hn' : ‖Real.logb C 2 * (n : ℝ)‖ ≤ psi ^ n := by
      simpa [Real.norm_of_nonneg hpsi_pow_nonneg] using hn
    exact (Real.le_norm_self (Real.logb C 2 * (n : ℝ))).trans hn'
  have htwo_pow_eq : (2 : ℝ) ^ n = C ^ (Real.logb C 2 * (n : ℝ)) := by
    calc
      (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := by
        exact (Real.rpow_natCast (2 : ℝ) n).symm
      _ = (C ^ Real.logb C 2) ^ (n : ℝ) := by
        have hC_ne : C ≠ 1 := ne_of_gt hC
        have hlogb : C ^ Real.logb C (2 : ℝ) = (2 : ℝ) := by
          exact Real.rpow_logb (b := C) (b_pos := hC_pos) (b_ne_one := hC_ne)
            (by norm_num : 0 < (2 : ℝ))
        conv_lhs => rw [← hlogb]
      _ = C ^ (Real.logb C 2 * (n : ℝ)) := by
        rw [← Real.rpow_mul (le_of_lt hC_pos)]
  have htwo_le_cpsi : (2 : ℝ) ^ n ≤ C ^ (psi ^ n) := by
    rw [htwo_pow_eq]
    exact (Real.monotone_rpow_of_base_ge_one hC_ge) hlog_le
  have hexp_le : psi ^ n ≤ psi ^ n + (n : ℝ) ^ 2 + 1 := by
    nlinarith [sq_nonneg (n : ℝ)]
  have htwo_le_cfull : (2 : ℝ) ^ n ≤ C ^ (psi ^ n + (n : ℝ) ^ 2 + 1) :=
    htwo_le_cpsi.trans ((Real.monotone_rpow_of_base_ge_one hC_ge) hexp_le)
  have hfloor_nat : (2 : ℕ) ^ n ≤ sharp_lower_floor_bound psi C n := by
    dsimp [sharp_lower_floor_bound]
    have hcast : (((2 : ℕ) ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by
      norm_num
    exact Nat.le_floor (by simpa [hcast] using htwo_le_cfull)
  have htwo_le_beta : (2 : ℝ) ^ n ≤ (sharp_lower_floor_bound psi C n : ℝ) := by
    exact_mod_cast hfloor_nat
  have htwo_le_window :
      (2 : ℝ) ^ n ≤
        weighted_window d (fun _ : Fin d => 1) (sharp_lower_floor_bound psi C) n := by
    dsimp [weighted_window]
    classical
    have hprod_indicator :
        (∏ j : Fin d, if j = i0 then (2 : ℝ) ^ n else 1) = (2 : ℝ) ^ n := by
      simpa using
        (Finset.prod_ite_eq' (s := (Finset.univ : Finset (Fin d))) (a := i0)
          (b := fun _ : Fin d => (2 : ℝ) ^ n))
    have hprod_le :
        (∏ j : Fin d, if j = i0 then (2 : ℝ) ^ n else 1) ≤
          ∏ j : Fin d,
            (sharp_lower_floor_bound psi C (n + j.val) : ℝ) ^ ((fun _ : Fin d => 1) j) := by
      refine Finset.prod_le_prod ?_ ?_
      · intro j _
        by_cases hj : j = i0
        · simp [hj]
        · simp [hj]
      · intro j _
        by_cases hj : j = i0
        · subst j
          simpa [i0] using htwo_le_beta
        · have hj_one : 1 ≤ (sharp_lower_floor_bound psi C (n + j.val) : ℝ) := by
            exact_mod_cast hbeta_pos (n + j.val)
          simpa [hj] using hj_one
    simpa [hprod_indicator]
      using hprod_le
  exact htwo_le_window

@[blueprint "lem:sharp-floor-bounds-summable"
  (statement := /-- Let $d\ge2$, let $\psi$ be the sharp base for $d$, and let $C>1$.
    Put $\beta_n=\lfloor C^{\psi^n+n^2+1}\rfloor$ for $n\in\mathbb N$. Then
    \[
      \sum_{n=0}^{\infty}
        \frac{1}{\beta_n\beta_{n+1}\cdots\beta_{n+d-1}}
    \]
    converges. -/)
  (proof := /-- By
    \cref{lem:sharp-floor-bounds-summable-window-ge-two-pow-eventually}, for all sufficiently
    large $n$ the all-ones lower window is at least $2^n$. On this tail the window is
    positive, so taking reciprocals reverses the inequality and the norm of the reciprocal
    window is at most $(2^{-1})^n$. The geometric series with ratio $2^{-1}$ is summable,
    and the eventual comparison test gives the claimed summability. -/)
  (title := /-- Summability for the lower sharp floor bound -/)
  (latexEnv := "lemma")]
lemma sharp_floor_bounds_summable
    {d : ℕ} {psi C : ℝ}
    (hd : 2 ≤ d)
    (hpsi : is_sharp_base d psi)
    (hC : 1 < C) :
    Summable
      (fun n : ℕ =>
        (weighted_window d (fun _ : Fin d => 1) (sharp_lower_floor_bound psi C) n)⁻¹) := by
  have hgeom : Summable (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) := by
    exact summable_geometric_of_abs_lt_one (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [sharp_floor_bounds_summable_window_ge_two_pow_eventually hd hpsi hC] with n hwindow
  let W : ℝ :=
    weighted_window d (fun _ : Fin d => 1) (sharp_lower_floor_bound psi C) n
  have htwo_pos : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hW_pos : 0 < W := htwo_pos.trans_le (by simpa [W] using hwindow)
  have hW_inv_nonneg : 0 ≤ W⁻¹ := inv_nonneg.mpr (le_of_lt hW_pos)
  have hinv_le : W⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ := by
    exact (inv_le_inv₀ hW_pos htwo_pos).2 (by simpa [W] using hwindow)
  have hnorm : ‖W⁻¹‖ = W⁻¹ := Real.norm_of_nonneg hW_inv_nonneg
  calc
    ‖(weighted_window d (fun _ : Fin d => 1) (sharp_lower_floor_bound psi C) n)⁻¹‖ = W⁻¹ := by
      simpa [W] using hnorm
    _ ≤ ((2 : ℝ) ^ n)⁻¹ := hinv_le
    _ = ((2 : ℝ)⁻¹) ^ n := by
      rw [inv_pow]

@[blueprint "lem:sharp-floor-bounds-separated"
  (statement := /-- Let $d\ge2$, let $\psi$ be the sharp base for $d$, and let $C>1$.
    The lower and upper sharp floor bounds satisfy
    $\beta_n/\gamma_n\to0$. -/)
  (proof := /-- By \cref{def:sharp-lower-floor-bound, def:sharp-upper-floor-bound}, write
    $e_n=\psi^n+n^2+1$. The numerator is at most $C^{e_n}$. Since $C>1$ and
    $\psi>1$, the powers $C^{e_n+n}$ eventually exceed $2$, and then
    $\lfloor C^{e_n+n}\rfloor\ge C^{e_n+n}/2$. Hence, eventually,
    $0\le\beta_n/\gamma_n\le 2C^{-n}=2(C^{-1})^n$. The base $C^{-1}$ lies in
    $[0,1)$, so the geometric majorant tends to $0$; the squeeze theorem gives
    $\beta_n/\gamma_n\to0$. -/)
  (title := /-- Separation of the sharp floor bounds -/)
  (latexEnv := "lemma")]
lemma sharp_floor_bounds_separated
    {d : ℕ} {psi C : ℝ}
    (hd : 2 ≤ d)
    (hpsi : is_sharp_base d psi)
    (hC : 1 < C) :
    Filter.Tendsto
      (fun n : ℕ =>
        (sharp_lower_floor_bound psi C n : ℝ) /
          (sharp_upper_floor_bound psi C n : ℝ)) Filter.atTop (𝓝 0) := by
  have hC_pos : 0 < C := lt_trans zero_lt_one hC
  have hpsi_pos : 0 < psi := lt_trans zero_lt_one hpsi.1
  have hgeo_base_nonneg : 0 ≤ C⁻¹ := inv_nonneg.mpr hC_pos.le
  have hgeo_base_lt_one : C⁻¹ < 1 := inv_lt_one_of_one_lt₀ hC
  have hgeo_pow : Filter.Tendsto (fun n : ℕ => (C⁻¹) ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hgeo_base_nonneg hgeo_base_lt_one
  have hgeo : Filter.Tendsto (fun n : ℕ => 2 * (C⁻¹) ^ n) Filter.atTop (𝓝 0) := by
    simpa using hgeo_pow.const_mul 2
  have hnonneg :
      ∀ᶠ n : ℕ in Filter.atTop,
        0 ≤ (sharp_lower_floor_bound psi C n : ℝ) /
          (sharp_upper_floor_bound psi C n : ℝ) :=
    Filter.Eventually.of_forall fun n => div_nonneg (by positivity) (by positivity)
  have hpow_large : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ C ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt hC).eventually_ge_atTop 2
  have hupper_bound :
      ∀ᶠ n : ℕ in Filter.atTop,
        (sharp_lower_floor_bound psi C n : ℝ) /
            (sharp_upper_floor_bound psi C n : ℝ) ≤ 2 * (C⁻¹) ^ n := by
    filter_upwards [hpow_large] with n hnCpow
    let lowerExp : ℝ := psi ^ n + (n : ℝ) ^ 2 + 1
    let upperExp : ℝ := psi ^ n + (n : ℝ) ^ 2 + (n : ℝ) + 1
    have hlower_pos : 0 < C ^ lowerExp := Real.rpow_pos_of_pos hC_pos lowerExp
    have hupper_pos : 0 < C ^ upperExp := Real.rpow_pos_of_pos hC_pos upperExp
    have hupper_ge_nat_exp : (n : ℝ) ≤ upperExp := by
      have hpsi_pow_nonneg : 0 ≤ psi ^ n := pow_nonneg hpsi_pos.le n
      have hn_sq_nonneg : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
      dsimp [upperExp]
      nlinarith
    have hCpow_le_upper : C ^ n ≤ C ^ upperExp := by
      calc
        C ^ n = C ^ (n : ℝ) := by rw [Real.rpow_natCast]
        _ ≤ C ^ upperExp := Real.rpow_le_rpow_of_exponent_le hC.le hupper_ge_nat_exp
    have hupper_ge_two : (2 : ℝ) ≤ C ^ upperExp := hnCpow.trans hCpow_le_upper
    have hfloor_upper_lower : C ^ upperExp / 2 ≤ (Nat.floor (C ^ upperExp) : ℝ) := by
      have hlt : C ^ upperExp < (Nat.floor (C ^ upperExp) : ℝ) + 1 :=
        Nat.lt_floor_add_one (C ^ upperExp)
      have hstrict : C ^ upperExp / 2 < (Nat.floor (C ^ upperExp) : ℝ) := by
        nlinarith
      exact le_of_lt hstrict
    have hfloor_num : (Nat.floor (C ^ lowerExp) : ℝ) ≤ C ^ lowerExp :=
      Nat.floor_le hlower_pos.le
    have hhalf_pos : 0 < C ^ upperExp / 2 := by positivity
    have hden_nonneg : 0 ≤ (Nat.floor (C ^ upperExp) : ℝ) := by positivity
    have hratio_le :
        (Nat.floor (C ^ lowerExp) : ℝ) / (Nat.floor (C ^ upperExp) : ℝ) ≤
          C ^ lowerExp / (C ^ upperExp / 2) :=
      (div_le_div_of_nonneg_right hfloor_num hden_nonneg).trans
        (div_le_div_of_nonneg_left hlower_pos.le hhalf_pos hfloor_upper_lower)
    have hpow_ratio : C ^ lowerExp / (C ^ upperExp / 2) = 2 * (C⁻¹) ^ n := by
      have hupper_eq : upperExp = lowerExp + (n : ℝ) := by
        dsimp [upperExp, lowerExp]
        ring
      have hpow_upper : C ^ upperExp = C ^ lowerExp * C ^ n := by
        calc
          C ^ upperExp = C ^ (lowerExp + (n : ℝ)) := by rw [hupper_eq]
          _ = C ^ lowerExp * C ^ (n : ℝ) := Real.rpow_add hC_pos lowerExp (n : ℝ)
          _ = C ^ lowerExp * C ^ n := by rw [Real.rpow_natCast]
      rw [hpow_upper, inv_pow]
      have hlower_ne : C ^ lowerExp ≠ 0 := hlower_pos.ne'
      have hnatpow_ne : C ^ n ≠ 0 := pow_ne_zero n hC_pos.ne'
      field_simp [hlower_ne, hnatpow_ne]
    have htarget :
        (Nat.floor (C ^ lowerExp) : ℝ) / (Nat.floor (C ^ upperExp) : ℝ) ≤
          2 * (C⁻¹) ^ n := by
      exact hratio_le.trans_eq hpow_ratio
    simpa [sharp_lower_floor_bound, sharp_upper_floor_bound, lowerExp, upperExp] using htarget
  exact squeeze_zero' hnonneg hupper_bound hgeo

@[blueprint "lem:sharp-floor-condition-diverges"
  (statement := /-- Let $d\in\mathbb N$ and let $\psi,C\in\mathbb R$. Assume that
    $2\le d$, that $\psi$ is the sharp base for $d$ in the sense of
    \cref{def:is-sharp-base}, and that $1<C$. For the constant weight vector
    $w:\operatorname{Fin}(d)\to\mathbb N$ with $w_j=1$ for every $j$, the sequence
    \[
      n\mapsto \operatorname{negative\_condition\_term}
        (d,w,\operatorname{sharp\_lower\_floor\_bound}(\psi,C),
        \operatorname{sharp\_upper\_floor\_bound}(\psi,C),n)
    \]
    tends to $+\infty$ as $n\to\infty$. -/)
  (proof := /-- By \cref{lem:sharp-floor-bounds-basic}, the lower and upper sharp floor
    bounds are positive. For all sufficiently large $n$, one has $2\le C^n$; since every
    lower exponent used at an index at least $n$ is at least $n$, each lower floor in the
    numerator is bounded below by one half of its defining real power, while every lower or
    upper floor in a denominator is bounded above by its defining real power. Substituting
    these estimates into \cref{def:negative-condition-term} gives a lower bound equal to
    $2^{-(d+1)}C^{E_n}$, where $E_n$ is the sum of the resulting exponent differences plus
    the final lower exponent. Writing the upper exponent as the corresponding lower exponent
    plus its index, the adjacent lower exponents telescope. The identity
    $\psi^d=\psi^{d-1}+1$ from \cref{def:is-sharp-base} cancels the remaining exponential
    part, and the discarded nonnegative index sum is at most $d(n+d)$. Hence, for all
    sufficiently large $n$, $E_n\ge n$. The lower bound
    $2^{-(d+1)}C^n$ tends to $+\infty$, so the sharp negative-condition term tends to
    $+\infty$. -/)
  (title := /-- Divergence of the sharp negative-condition term -/)
  (latexEnv := "lemma")]
lemma sharp_floor_condition_diverges
    {d : ℕ} {psi C : ℝ}
    (hd : 2 ≤ d)
    (hpsi : is_sharp_base d psi)
    (hC : 1 < C) :
    Filter.Tendsto
      (negative_condition_term d (fun _ : Fin d => 1)
        (sharp_lower_floor_bound psi C) (sharp_upper_floor_bound psi C))
      Filter.atTop Filter.atTop := by
  classical
  have hbeta_pos_seq : positive_nat_seq (sharp_lower_floor_bound psi C) :=
    (sharp_floor_bounds_basic hd hpsi hC).1
  have hgamma_pos_seq : positive_nat_seq (sharp_upper_floor_bound psi C) :=
    (sharp_floor_bounds_basic hd hpsi hC).2.1
  have hpsi_gt : 1 < psi := hpsi.1
  have hpsi_pos : 0 < psi := zero_lt_one.trans hpsi_gt
  have hC_pos : 0 < C := zero_lt_one.trans hC
  have hC_ge : 1 ≤ C := le_of_lt hC
  have hd_pos : 0 < d := by omega
  have hpow_atTop : Filter.Tendsto (fun n : ℕ => C ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hC
  have hscale_pos : 0 < ((2 : ℝ)⁻¹) ^ (d + 1) := pow_pos (by norm_num) _
  have hscale_atTop :
      Filter.Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ (d + 1) * C ^ n)
        Filter.atTop Filter.atTop := by
    exact (Filter.tendsto_const_mul_atTop_of_pos hscale_pos).2 hpow_atTop
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hscale_atTop
  have hpow_large : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ C ^ n :=
    hpow_atTop.eventually_ge_atTop 2
  filter_upwards [hpow_large, Filter.eventually_ge_atTop (d * d + 5 * d + 10)] with n hnCpow hnlarge
  let lowerExp : ℕ → ℝ := fun k => psi ^ k + (k : ℝ) ^ 2 + 1
  let upperExp : ℕ → ℝ := fun k => psi ^ k + (k : ℝ) ^ 2 + (k : ℝ) + 1
  let extra : Fin d → ℝ := fun j => if j.val + 1 = d then 0 else ((n + j.val + 1 : ℕ) : ℝ)
  let denomExp : Fin d → ℝ := fun j => lowerExp (n + j.val + 1) + extra j
  let diffExp : Fin d → ℝ := fun j => lowerExp (n + j.val) - denomExp j
  let idealRatio : Fin d → ℝ := fun j => (2 : ℝ)⁻¹ * C ^ diffExp j
  let actualRatio : Fin d → ℝ := fun j =>
    if j.val + 1 = d then
      (sharp_lower_floor_bound psi C (n + j.val) : ℝ) /
        (sharp_lower_floor_bound psi C (n + j.val + 1) : ℝ)
    else
      (sharp_lower_floor_bound psi C (n + j.val) : ℝ) /
        (sharp_upper_floor_bound psi C (n + j.val + 1) : ℝ)
  have hfloor_half : ∀ {x : ℝ}, 2 ≤ x → x / 2 ≤ (Nat.floor x : ℝ) := by
    intro x hx
    have hlt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
    have hstrict : x / 2 < (Nat.floor x : ℝ) := by nlinarith
    exact le_of_lt hstrict
  have hlower_floor_ge :
      ∀ k : ℕ, n ≤ k → C ^ lowerExp k / 2 ≤ (sharp_lower_floor_bound psi C k : ℝ) := by
    intro k hnk
    have hnk_real : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
    have hpsi_pow_nonneg : 0 ≤ psi ^ k := pow_nonneg hpsi_pos.le k
    have hsquare_nonneg : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg (k : ℝ)
    have hn_le_exp : (n : ℝ) ≤ lowerExp k := by
      dsimp [lowerExp]
      nlinarith
    have hCpow_le : C ^ n ≤ C ^ lowerExp k := by
      calc
        C ^ n = C ^ (n : ℝ) := by rw [Real.rpow_natCast]
        _ ≤ C ^ lowerExp k := (Real.monotone_rpow_of_base_ge_one hC_ge) hn_le_exp
    have hlarge : (2 : ℝ) ≤ C ^ lowerExp k := hnCpow.trans hCpow_le
    dsimp [sharp_lower_floor_bound, lowerExp]
    exact hfloor_half hlarge
  have hlower_floor_upper :
      ∀ k : ℕ, (sharp_lower_floor_bound psi C k : ℝ) ≤ C ^ lowerExp k := by
    intro k
    dsimp [sharp_lower_floor_bound, lowerExp]
    exact Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hC_pos _))
  have hupper_floor_upper :
      ∀ k : ℕ, (sharp_upper_floor_bound psi C k : ℝ) ≤ C ^ upperExp k := by
    intro k
    dsimp [sharp_upper_floor_bound, upperExp]
    exact Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hC_pos _))
  have hactualRatio_ge : ∀ j : Fin d, idealRatio j ≤ actualRatio j := by
    intro j
    have hnum_lower :
        C ^ lowerExp (n + j.val) / 2 ≤
          (sharp_lower_floor_bound psi C (n + j.val) : ℝ) :=
      hlower_floor_ge (n + j.val) (by omega)
    have hnum_pos : 0 < (sharp_lower_floor_bound psi C (n + j.val) : ℝ) := by
      exact_mod_cast hbeta_pos_seq (n + j.val)
    by_cases hj : j.val + 1 = d
    · have hden_upper :
          (sharp_lower_floor_bound psi C (n + j.val + 1) : ℝ) ≤
            C ^ lowerExp (n + j.val + 1) :=
        hlower_floor_upper (n + j.val + 1)
      have hden_pos : 0 < (sharp_lower_floor_bound psi C (n + j.val + 1) : ℝ) := by
        exact_mod_cast hbeta_pos_seq (n + j.val + 1)
      have hpow_den_pos : 0 < C ^ lowerExp (n + j.val + 1) :=
        Real.rpow_pos_of_pos hC_pos _
      have hideal_eq :
          idealRatio j = (C ^ lowerExp (n + j.val) / 2) /
            C ^ lowerExp (n + j.val + 1) := by
        dsimp [idealRatio, diffExp, denomExp, extra]
        simp [hj, Real.rpow_sub hC_pos]
        ring
      have hdiv1 :
          (C ^ lowerExp (n + j.val) / 2) / C ^ lowerExp (n + j.val + 1) ≤
            (sharp_lower_floor_bound psi C (n + j.val) : ℝ) /
              C ^ lowerExp (n + j.val + 1) :=
        div_le_div_of_nonneg_right hnum_lower hpow_den_pos.le
      have hdiv2 :
          (sharp_lower_floor_bound psi C (n + j.val) : ℝ) /
              C ^ lowerExp (n + j.val + 1) ≤
            (sharp_lower_floor_bound psi C (n + j.val) : ℝ) /
              (sharp_lower_floor_bound psi C (n + j.val + 1) : ℝ) :=
        div_le_div_of_nonneg_left hnum_pos.le hden_pos hden_upper
      simpa [actualRatio, hj, hideal_eq] using hdiv1.trans hdiv2
    · have hdenom_eq : denomExp j = upperExp (n + j.val + 1) := by
        dsimp [denomExp, extra, upperExp, lowerExp]
        simp [hj]
        ring
      have hden_upper :
          (sharp_upper_floor_bound psi C (n + j.val + 1) : ℝ) ≤
            C ^ upperExp (n + j.val + 1) :=
        hupper_floor_upper (n + j.val + 1)
      have hden_pos : 0 < (sharp_upper_floor_bound psi C (n + j.val + 1) : ℝ) := by
        exact_mod_cast hgamma_pos_seq (n + j.val + 1)
      have hpow_den_pos : 0 < C ^ upperExp (n + j.val + 1) :=
        Real.rpow_pos_of_pos hC_pos _
      have hideal_eq :
          idealRatio j = (C ^ lowerExp (n + j.val) / 2) /
            C ^ upperExp (n + j.val + 1) := by
        dsimp [idealRatio, diffExp]
        rw [hdenom_eq]
        rw [Real.rpow_sub hC_pos]
        ring
      have hdiv1 :
          (C ^ lowerExp (n + j.val) / 2) / C ^ upperExp (n + j.val + 1) ≤
            (sharp_lower_floor_bound psi C (n + j.val) : ℝ) /
              C ^ upperExp (n + j.val + 1) :=
        div_le_div_of_nonneg_right hnum_lower hpow_den_pos.le
      have hdiv2 :
          (sharp_lower_floor_bound psi C (n + j.val) : ℝ) /
              C ^ upperExp (n + j.val + 1) ≤
            (sharp_lower_floor_bound psi C (n + j.val) : ℝ) /
              (sharp_upper_floor_bound psi C (n + j.val + 1) : ℝ) :=
        div_le_div_of_nonneg_left hnum_pos.le hden_pos hden_upper
      simpa [actualRatio, hj, hideal_eq] using hdiv1.trans hdiv2
  have hidealRatio_nonneg : ∀ j : Fin d, 0 ≤ idealRatio j := by
    intro j
    dsimp [idealRatio]
    positivity
  have hprod_ge : (∏ j : Fin d, idealRatio j) ≤ ∏ j : Fin d, actualRatio j := by
    exact Finset.prod_le_prod (fun j _ => hidealRatio_nonneg j) (fun j _ => hactualRatio_ge j)
  have hfinal_lower :
      (2 : ℝ)⁻¹ * C ^ lowerExp (n + d - 1) ≤
        (sharp_lower_floor_bound psi C (n + d - 1) : ℝ) := by
    have hge := hlower_floor_ge (n + d - 1) (by omega)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hge
  have hactual_prod_nonneg : 0 ≤ ∏ j : Fin d, actualRatio j := by
    refine Finset.prod_nonneg ?_
    intro j _
    dsimp [actualRatio]
    split_ifs
    · exact div_nonneg (by positivity) (by positivity)
    · exact div_nonneg (by positivity) (by positivity)
  have hfinal_nonneg : 0 ≤ (2 : ℝ)⁻¹ * C ^ lowerExp (n + d - 1) := by positivity
  have hideal_le_term :
      (∏ j : Fin d, idealRatio j) * ((2 : ℝ)⁻¹ * C ^ lowerExp (n + d - 1)) ≤
        negative_condition_term d (fun _ : Fin d => 1)
          (sharp_lower_floor_bound psi C) (sharp_upper_floor_bound psi C) n := by
    have hmul := mul_le_mul hprod_ge hfinal_lower hfinal_nonneg hactual_prod_nonneg
    simpa [negative_condition_term, actualRatio, pow_one] using hmul
  have hprod_ideal_eq :
      (∏ j : Fin d, idealRatio j) * ((2 : ℝ)⁻¹ * C ^ lowerExp (n + d - 1)) =
        ((2 : ℝ)⁻¹) ^ (d + 1) * C ^ ((∑ j : Fin d, diffExp j) + lowerExp (n + d - 1)) := by
    have hpows : (∏ j : Fin d, C ^ diffExp j) = C ^ (∑ j : Fin d, diffExp j) := by
      simpa using
        (Real.rpow_sum_of_pos hC_pos diffExp (Finset.univ : Finset (Fin d))).symm
    have hconst : (∏ _j : Fin d, (2 : ℝ)⁻¹) = ((2 : ℝ)⁻¹) ^ d := by
      simp
    have hprod : (∏ j : Fin d, idealRatio j) = ((2 : ℝ)⁻¹) ^ d * C ^ (∑ j : Fin d, diffExp j) := by
      dsimp [idealRatio]
      rw [Finset.prod_mul_distrib, hconst, hpows]
    calc
      (∏ j : Fin d, idealRatio j) * ((2 : ℝ)⁻¹ * C ^ lowerExp (n + d - 1))
          = (((2 : ℝ)⁻¹) ^ d * (2 : ℝ)⁻¹) *
              (C ^ (∑ j : Fin d, diffExp j) * C ^ lowerExp (n + d - 1)) := by
        rw [hprod]
        ring
      _ = ((2 : ℝ)⁻¹) ^ (d + 1) *
            (C ^ (∑ j : Fin d, diffExp j) * C ^ lowerExp (n + d - 1)) := by
        rw [pow_succ]
      _ = ((2 : ℝ)⁻¹) ^ (d + 1) *
            C ^ ((∑ j : Fin d, diffExp j) + lowerExp (n + d - 1)) := by
        rw [← Real.rpow_add hC_pos]
  have hsum_decomp :
      (∑ j : Fin d, diffExp j) =
        (∑ j : Fin d, (lowerExp (n + j.val) - lowerExp (n + j.val + 1))) -
          ∑ j : Fin d, extra j := by
    have hpoint : ∀ j : Fin d,
        diffExp j = (lowerExp (n + j.val) - lowerExp (n + j.val + 1)) - extra j := by
      intro j
      dsimp [diffExp, denomExp]
      ring
    calc
      (∑ j : Fin d, diffExp j) =
          ∑ j : Fin d, ((lowerExp (n + j.val) - lowerExp (n + j.val + 1)) - extra j) := by
        exact Finset.sum_congr rfl (fun j _ => hpoint j)
      _ = (∑ j : Fin d, (lowerExp (n + j.val) - lowerExp (n + j.val + 1))) -
            ∑ j : Fin d, extra j := by
        simp [Finset.sum_sub_distrib]
  have htele :
      (∑ j : Fin d, (lowerExp (n + j.val) - lowerExp (n + j.val + 1))) =
        lowerExp n - lowerExp (n + d) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => lowerExp (n + i) - lowerExp (n + i + 1)) d]
    have htel := Finset.sum_range_sub (fun i : ℕ => lowerExp (n + i)) d
    have hneg :
        (∑ i ∈ Finset.range d, (lowerExp (n + i) - lowerExp (n + i + 1))) =
          -∑ i ∈ Finset.range d, (lowerExp (n + (i + 1)) - lowerExp (n + i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hiadd : n + i + 1 = n + (i + 1) := by omega
      rw [hiadd]
      ring
    rw [hneg, htel]
    simp
  have hextra_le :
      (∑ j : Fin d, extra j) ≤ (d : ℝ) * ((n : ℝ) + (d : ℝ)) := by
    calc
      (∑ j : Fin d, extra j) ≤ ∑ _j : Fin d, ((n : ℝ) + (d : ℝ)) := by
        refine Finset.sum_le_sum ?_
        intro j _
        dsimp [extra]
        by_cases hj : j.val + 1 = d
        · simp [hj]
          positivity
        · have hj_le : j.val + 1 ≤ d := by omega
          have hcast : ((n + j.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) + (d : ℝ) := by
            exact_mod_cast (by omega : n + j.val + 1 ≤ n + d)
          simpa [hj] using hcast
      _ = (d : ℝ) * ((n : ℝ) + (d : ℝ)) := by
        simp
        ring
  have hsharp_pow : psi ^ (n + d) = psi ^ (n + d - 1) + psi ^ n := by
    have hnd_sub : n + d - 1 = n + (d - 1) := by omega
    calc
      psi ^ (n + d) = psi ^ n * psi ^ d := by rw [pow_add]
      _ = psi ^ n * (psi ^ (d - 1) + 1) := by rw [hpsi.2.1]
      _ = psi ^ n * psi ^ (d - 1) + psi ^ n := by ring
      _ = psi ^ (n + d - 1) + psi ^ n := by rw [hnd_sub, pow_add]
  have hbase_combo :
      lowerExp n - lowerExp (n + d) + lowerExp (n + d - 1) =
        (n : ℝ) ^ 2 - 2 * (n : ℝ) - 2 * (d : ℝ) + 2 := by
    dsimp [lowerExp]
    rw [hsharp_pow]
    have hle_nd : 1 ≤ n + d := by omega
    have hcast_nd_sub : ((n + d - 1 : ℕ) : ℝ) = (n : ℝ) + (d : ℝ) - 1 := by
      rw [Nat.cast_sub hle_nd]
      push_cast
      ring
    rw [hcast_nd_sub]
    push_cast
    ring_nf
  have htotal_ge_n :
      (n : ℝ) ≤ (∑ j : Fin d, diffExp j) + lowerExp (n + d - 1) := by
    have hnlarge_real : ((d * d + 5 * d + 10 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hnlarge
    have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hd_nonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    have hthreshold : (d : ℝ) ^ 2 + 5 * (d : ℝ) + 10 ≤ (n : ℝ) := by
      simpa [pow_two] using hnlarge_real
    have hmul_large : (n : ℝ) * ((d : ℝ) ^ 2 + 5 * (d : ℝ) + 10) ≤ (n : ℝ) ^ 2 := by
      simpa [pow_two] using mul_le_mul_of_nonneg_left hthreshold hn_nonneg
    have hpoly :
        (n : ℝ) ≤
          ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 2 * (d : ℝ) + 2) -
            (d : ℝ) * ((n : ℝ) + (d : ℝ)) := by
      nlinarith [hmul_large, hthreshold, hn_nonneg, hd_nonneg]
    calc
      (n : ℝ) ≤
          ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 2 * (d : ℝ) + 2) -
            (d : ℝ) * ((n : ℝ) + (d : ℝ)) := hpoly
      _ = (lowerExp n - lowerExp (n + d) + lowerExp (n + d - 1)) -
            (d : ℝ) * ((n : ℝ) + (d : ℝ)) := by rw [hbase_combo]
      _ ≤ (lowerExp n - lowerExp (n + d) + lowerExp (n + d - 1)) -
            ∑ j : Fin d, extra j := by
        exact sub_le_sub_left hextra_le _
      _ = (∑ j : Fin d, diffExp j) + lowerExp (n + d - 1) := by
        rw [hsum_decomp, htele]
        ring
  have hpow_exp_ge : C ^ n ≤ C ^ ((∑ j : Fin d, diffExp j) + lowerExp (n + d - 1)) := by
    calc
      C ^ n = C ^ (n : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ C ^ ((∑ j : Fin d, diffExp j) + lowerExp (n + d - 1)) :=
        (Real.monotone_rpow_of_base_ge_one hC_ge) htotal_ge_n
  have hscale_le_ideal :
      ((2 : ℝ)⁻¹) ^ (d + 1) * C ^ n ≤
        (∏ j : Fin d, idealRatio j) * ((2 : ℝ)⁻¹ * C ^ lowerExp (n + d - 1)) := by
    calc
      ((2 : ℝ)⁻¹) ^ (d + 1) * C ^ n ≤
          ((2 : ℝ)⁻¹) ^ (d + 1) *
            C ^ ((∑ j : Fin d, diffExp j) + lowerExp (n + d - 1)) :=
        mul_le_mul_of_nonneg_left hpow_exp_ge hscale_pos.le
      _ = (∏ j : Fin d, idealRatio j) * ((2 : ℝ)⁻¹ * C ^ lowerExp (n + d - 1)) := by
        rw [hprod_ideal_eq]
  exact hscale_le_ideal.trans hideal_le_term

@[blueprint "lem:sharp-floor-normalized-squeeze"
  (statement := /-- Let $d\in\mathbb N$ and let $\psi,C\in\mathbb R$. Assume $2\le d$,
    that $\psi$ is the sharp base for $d$ in the sense of \cref{def:is-sharp-base}, and
    that $1<C$. For every sequence $a:\mathbb N\to\mathbb N$, if
    \[
      \operatorname{sharp\_lower\_floor\_bound}(\psi,C,n)\le a_n\le
      \operatorname{sharp\_upper\_floor\_bound}(\psi,C,n)
    \]
    for every $n\in\mathbb N$, then
    $\operatorname{normalized\_by}(\psi,a,n)$ tends to $C$ as $n\to\infty$. -/)
  (proof := /-- From \cref{def:is-sharp-base} we have $\psi>1$. Define
    \[
      U_n=C^{1+n^2/\psi^n+n/\psi^n+1/\psi^n}.
    \]
    The standard polynomial-over-exponential limits for the base $\psi>1$ show that
    $U_n\to C$. Since $C>1$, eventually $2\le C^{n^2+1}$; hence
    $C^{\psi^n}+1\le C^{\psi^n+n^2+1}$. The lower bound in
    \cref{def:sharp-lower-floor-bound}, together with the inequality
    $x-1<\lfloor x\rfloor$, implies that eventually
    $C^{\psi^n}\le a_n$. Raising this inequality to the non-negative exponent
    $(\psi^n)^{-1}$ and using \cref{def:normalized-by} gives
    $C\le \operatorname{normalized\_by}(\psi,a,n)$ eventually. The upper bound in
    \cref{def:sharp-upper-floor-bound} gives
    $a_n\le C^{\psi^n+n^2+n+1}$, and the same monotonicity of real powers yields
    $\operatorname{normalized\_by}(\psi,a,n)\le U_n$ for every $n$. The squeeze theorem
    therefore gives
    $\operatorname{normalized\_by}(\psi,a,n)\to C$ as $n\to\infty$. -/)
  (title := /-- Normalized limit squeeze for sharp floor intervals -/)
  (latexEnv := "lemma")]
lemma sharp_floor_normalized_squeeze
    {d : ℕ} {psi C : ℝ}
    (hd : 2 ≤ d)
    (hpsi : is_sharp_base d psi)
    (hC : 1 < C) :
    ∀ a : ℕ → ℕ,
      (∀ n : ℕ,
        sharp_lower_floor_bound psi C n ≤ a n ∧
          a n ≤ sharp_upper_floor_bound psi C n) →
        Filter.Tendsto (fun n : ℕ => normalized_by psi a n) Filter.atTop (𝓝 C) := by
  intro a ha
  rcases hpsi with ⟨hpsi_gt, _, _⟩
  have hpsi_pos : 0 < psi := lt_trans zero_lt_one hpsi_gt
  have hC_pos : 0 < C := lt_trans zero_lt_one hC
  have hC_nonneg : 0 ≤ C := le_of_lt hC_pos
  let upperExp : ℕ → ℝ := fun n =>
    1 + ((n : ℝ) ^ 2 / psi ^ n + ((n : ℝ) / psi ^ n + 1 / psi ^ n))
  let upper : ℕ → ℝ := fun n => C ^ upperExp n
  have hquad :
      Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / psi ^ n) Filter.atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 2 hpsi_gt
  have hlin :
      Filter.Tendsto (fun n : ℕ => (n : ℝ) / psi ^ n) Filter.atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hpsi_gt
  have hone :
      Filter.Tendsto (fun n : ℕ => (1 : ℝ) / psi ^ n) Filter.atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 hpsi_gt
  have hUpperExp : Filter.Tendsto upperExp Filter.atTop (𝓝 1) := by
    dsimp [upperExp]
    simpa using (tendsto_const_nhds.add (hquad.add (hlin.add hone)))
  have hUpper : Filter.Tendsto upper Filter.atTop (𝓝 C) := by
    have hcont : ContinuousAt (fun y : ℝ => C ^ y) 1 :=
      Real.continuousAt_const_rpow (ne_of_gt hC_pos)
    simpa [upper, Real.rpow_one] using hcont.tendsto.comp hUpperExp
  have htwo_poly : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ C ^ ((n : ℝ) ^ 2 + 1) := by
    have hpow_atTop : Filter.Tendsto (fun n : ℕ => C ^ n) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hC
    have hpow_ge_two : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ C ^ n :=
      hpow_atTop.eventually_ge_atTop 2
    filter_upwards [hpow_ge_two] with n hn
    have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 + 1 := by
      nlinarith [sq_nonneg ((n : ℝ) - (1 / 2 : ℝ))]
    calc
      (2 : ℝ) ≤ C ^ n := hn
      _ = C ^ (n : ℝ) := by
        rw [Real.rpow_natCast]
      _ ≤ C ^ ((n : ℝ) ^ 2 + 1) :=
        (Real.rpow_le_rpow_left_iff hC).2 hn_le
  have hlower_floor :
      ∀ᶠ n : ℕ in Filter.atTop,
        C ^ (psi ^ n) ≤ (sharp_lower_floor_bound psi C n : ℝ) := by
    filter_upwards [htwo_poly] with n htwo
    dsimp [sharp_lower_floor_bound]
    have hpsi_pow_pos : 0 < psi ^ n := pow_pos hpsi_pos n
    have hC_psi_ge_one : 1 ≤ C ^ (psi ^ n) := by
      simpa using
        (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt hC)
          (le_of_lt hpsi_pow_pos))
    have hsum_le_twice : C ^ (psi ^ n) + 1 ≤ C ^ (psi ^ n) * 2 := by
      nlinarith [hC_psi_ge_one]
    have hmul_le :
        C ^ (psi ^ n) * 2 ≤ C ^ (psi ^ n) * C ^ ((n : ℝ) ^ 2 + 1) := by
      exact mul_le_mul_of_nonneg_left htwo (le_of_lt (Real.rpow_pos_of_pos hC_pos (psi ^ n)))
    have hpow_add :
        C ^ (psi ^ n) * C ^ ((n : ℝ) ^ 2 + 1) =
          C ^ (psi ^ n + (n : ℝ) ^ 2 + 1) := by
      rw [← Real.rpow_add hC_pos]
      ring_nf
    have hfloor_arg : C ^ (psi ^ n) + 1 ≤ C ^ (psi ^ n + (n : ℝ) ^ 2 + 1) := by
      calc
        C ^ (psi ^ n) + 1 ≤ C ^ (psi ^ n) * 2 := hsum_le_twice
        _ ≤ C ^ (psi ^ n) * C ^ ((n : ℝ) ^ 2 + 1) := hmul_le
        _ = C ^ (psi ^ n + (n : ℝ) ^ 2 + 1) := hpow_add
    have hfloor_lt :
        C ^ (psi ^ n + (n : ℝ) ^ 2 + 1) - 1 <
          (Nat.floor (C ^ (psi ^ n + (n : ℝ) ^ 2 + 1)) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hbase_le_sub :
        C ^ (psi ^ n) ≤ C ^ (psi ^ n + (n : ℝ) ^ 2 + 1) - 1 := by
      linarith
    exact le_of_lt (lt_of_le_of_lt hbase_le_sub hfloor_lt)
  have hlower_norm : ∀ᶠ n : ℕ in Filter.atTop, C ≤ normalized_by psi a n := by
    filter_upwards [hlower_floor] with n hlower
    have hpsi_pow_pos : 0 < psi ^ n := pow_pos hpsi_pos n
    have hpsi_pow_ne : psi ^ n ≠ 0 := ne_of_gt hpsi_pow_pos
    have hha : (sharp_lower_floor_bound psi C n : ℝ) ≤ (a n : ℝ) := by
      exact_mod_cast (ha n).1
    have hbase_le : C ^ (psi ^ n) ≤ (a n : ℝ) := le_trans hlower hha
    have hpow_le :
        (C ^ (psi ^ n)) ^ ((psi ^ n)⁻¹ : ℝ) ≤
          (a n : ℝ) ^ ((psi ^ n)⁻¹ : ℝ) :=
      Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos hC_pos (psi ^ n))) hbase_le
        (inv_nonneg.mpr (le_of_lt hpsi_pow_pos))
    have hleft : (C ^ (psi ^ n)) ^ ((psi ^ n)⁻¹ : ℝ) = C := by
      rw [← Real.rpow_mul hC_nonneg]
      have hmul : psi ^ n * (psi ^ n)⁻¹ = (1 : ℝ) := by
        exact mul_inv_cancel₀ hpsi_pow_ne
      rw [hmul, Real.rpow_one]
    simpa [normalized_by, hleft] using hpow_le
  have hupper_norm : ∀ᶠ n : ℕ in Filter.atTop, normalized_by psi a n ≤ upper n := by
    refine Filter.Eventually.of_forall ?_
    intro n
    have hpsi_pow_pos : 0 < psi ^ n := pow_pos hpsi_pos n
    have hpsi_pow_ne : psi ^ n ≠ 0 := ne_of_gt hpsi_pow_pos
    have ha_upper : (a n : ℝ) ≤ (sharp_upper_floor_bound psi C n : ℝ) := by
      exact_mod_cast (ha n).2
    have hfloor_upper :
        (sharp_upper_floor_bound psi C n : ℝ) ≤
          C ^ (psi ^ n + (n : ℝ) ^ 2 + (n : ℝ) + 1) := by
      dsimp [sharp_upper_floor_bound]
      exact Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hC_pos _))
    have hbase_le :
        (a n : ℝ) ≤ C ^ (psi ^ n + (n : ℝ) ^ 2 + (n : ℝ) + 1) :=
      le_trans ha_upper hfloor_upper
    have ha_nonneg : 0 ≤ (a n : ℝ) := by
      exact_mod_cast Nat.zero_le (a n)
    have hpow_le :
        (a n : ℝ) ^ ((psi ^ n)⁻¹ : ℝ) ≤
          (C ^ (psi ^ n + (n : ℝ) ^ 2 + (n : ℝ) + 1)) ^ ((psi ^ n)⁻¹ : ℝ) :=
      Real.rpow_le_rpow ha_nonneg hbase_le (inv_nonneg.mpr (le_of_lt hpsi_pow_pos))
    have hright :
        (C ^ (psi ^ n + (n : ℝ) ^ 2 + (n : ℝ) + 1)) ^ ((psi ^ n)⁻¹ : ℝ) =
          upper n := by
      dsimp [upper, upperExp]
      rw [← Real.rpow_mul hC_nonneg]
      congr 1
      field_simp [hpsi_pow_ne]
      ring
    simpa [normalized_by, hright] using hpow_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper hlower_norm hupper_norm

@[blueprint "lem:negative-floor-sequences-for-sharp"
  (statement := /-- Let $d\in\mathbb N$ with $d\ge2$, let $\psi$ be a sharp base for $d$ in
    the sense of \cref{def:is-sharp-base}, and let $C>1$. There exist sequences
    $\beta,\gamma:\mathbb N\to\mathbb N$ such that $\beta$ and $\gamma$ are admissible in
    the sense of \cref{def:interval-admissible}, the all-ones reciprocal lower windows
    $n\mapsto \operatorname{weighted\_window}(d,\mathbf 1,\beta,n)^{-1}$ are summable,
    $\beta_n/\gamma_n\to0$, and
    $\operatorname{negative\_condition\_term}(d,\mathbf 1,\beta,\gamma,n)\to+\infty$.
    Moreover, every sequence $a:\mathbb N\to\mathbb N$ satisfying
    $\beta_n\le a_n\le\gamma_n$ for all $n$ has normalized growth
    $\operatorname{normalized\_by}(\psi,a,n)\to C$. -/)
  (proof := /-- Take
    $\beta=\cref{def:sharp-lower-floor-bound}$ and
    $\gamma=\cref{def:sharp-upper-floor-bound}$. The admissibility assertion is
    \cref{lem:sharp-floor-bounds-basic}; summability is
    \cref{lem:sharp-floor-bounds-summable}; separation is
    \cref{lem:sharp-floor-bounds-separated}; divergence of the interval-construction term is
    \cref{lem:sharp-floor-condition-diverges}; and the universal normalized-growth conclusion
    is \cref{lem:sharp-floor-normalized-squeeze}. These five statements are precisely the
    conjuncts required for the existential conclusion. -/)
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
  refine ⟨sharp_lower_floor_bound psi C, sharp_upper_floor_bound psi C,
    sharp_floor_bounds_basic hd hpsi hC, sharp_floor_bounds_summable hd hpsi hC,
    sharp_floor_bounds_separated hd hpsi hC, sharp_floor_condition_diverges hd hpsi hC,
    sharp_floor_normalized_squeeze hd hpsi hC⟩

@[blueprint "lem:finite-prefix-modification-preserves-rationality"
  (statement := /-- Fix a window length $d$, weights $w : \operatorname{Fin}(d)\to\mathbb N$,
    and positive integer sequences $a,a' : \mathbb N\to\mathbb N$. If there is an index
    $N$ such that $a'_n=a_n$ for every $n\ge N$, and if the weighted series
    $\sum_{n\ge0} 1/\prod_{j<d} a_{n+j}^{w_j}$ is rational, then the corresponding
    weighted series $\sum_{n\ge0} 1/\prod_{j<d} (a'_{n+j})^{w_j}$ is rational. -/)
  (proof := /-- Let $N$ be an eventual agreement index. By \cref{def:weighted-window},
    every weighted window beginning at an index $n\ge N$ is identical for $a$ and $a'$.
    Write $f_n$ and $g_n$ for the all-ones summands of the two weighted series in
    \cref{def:weighted-series}. If $f$ is not summable, then the eventual equality implies
    that $g$ is not summable, so the Lean infinite-sum value of the second series is $0$ and
    is rational by \cref{def:rational-real}. If $f$ is summable, split both infinite sums at
    $N$. Their tails agree, and the finite initial difference is
    $\sum_{n<N}(g_n-f_n)$. This finite real sum is the image of the rational finite sum
    $\sum_{n<N}(1/\operatorname{weighted\_window\_rat}_{a'}(n)-
    1/\operatorname{weighted\_window\_rat}_{a}(n))$ by \cref{def:weighted-window-rat}.
    Adding this rational finite sum to the rational representative of the first series given
    by \cref{def:rational-real} gives a rational representative of the second series. -/)
  (title := /-- Finite prefix changes preserve rationality -/)
  (latexEnv := "lemma")]
lemma finite_prefix_modification_preserves_rationality
    {d : ℕ} {w : Fin d → ℕ} {a a' : ℕ → ℕ}
    (ha_pos : positive_nat_seq a)
    (ha'_pos : positive_nat_seq a')
    (htail : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a' n = a n)
    (hrat : rational_real (weighted_series d w a (fun _ : ℕ => 1))) :
    rational_real (weighted_series d w a' (fun _ : ℕ => 1)) := by
  classical
  rcases htail with ⟨N, hN⟩
  let f : ℕ → ℝ := fun n : ℕ => ((1 : ℕ) : ℝ) / weighted_window d w a n
  let g : ℕ → ℝ := fun n : ℕ => ((1 : ℕ) : ℝ) / weighted_window d w a' n
  have hwindow_tail : ∀ n : ℕ, N ≤ n → weighted_window d w a' n = weighted_window d w a n := by
    intro n hn
    unfold weighted_window
    apply Finset.prod_congr rfl
    intro j _
    rw [hN (n + j.val) (by omega)]
  have hfg_atTop : f =ᶠ[Filter.atTop] g := by
    refine Filter.eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    dsimp [f, g]
    rw [hwindow_tail n hn]
  change rational_real (∑' n : ℕ, g n)
  change rational_real (∑' n : ℕ, f n) at hrat
  by_cases hf : Summable f
  · have hg : Summable g := (summable_congr_atTop hfg_atTop).1 hf
    let deltaQ : ℚ :=
      ∑ n ∈ Finset.range N,
        ((1 : ℚ) / weighted_window_rat d w a' n - (1 : ℚ) / weighted_window_rat d w a n)
    rcases hrat with ⟨q, hq⟩
    refine ⟨q + deltaQ, ?_⟩
    have htail_tsum : (∑' n : ℕ, g (n + N)) = ∑' n : ℕ, f (n + N) := by
      apply tsum_congr
      intro n
      dsimp [f, g]
      rw [hwindow_tail (n + N) (by omega)]
    have htsum_g :
        (∑' n : ℕ, g n) =
          (∑ n ∈ Finset.range N, g n) + ∑' n : ℕ, g (n + N) := by
      simpa [add_comm, add_left_comm, add_assoc] using (hg.sum_add_tsum_nat_add N).symm
    have htsum_f :
        (∑' n : ℕ, f n) =
          (∑ n ∈ Finset.range N, f n) + ∑' n : ℕ, f (n + N) := by
      simpa [add_comm, add_left_comm, add_assoc] using (hf.sum_add_tsum_nat_add N).symm
    have htail_f_eq :
        (∑' n : ℕ, f (n + N)) =
          (∑' n : ℕ, f n) - ∑ n ∈ Finset.range N, f n := by
      rw [htsum_f]
      abel
    have hdelta_cast :
        ((deltaQ : ℚ) : ℝ) = ∑ n ∈ Finset.range N, (g n - f n) := by
      dsimp [deltaQ, f, g]
      simp [weighted_window, weighted_window_rat]
    calc
      ((q + deltaQ : ℚ) : ℝ) = (q : ℝ) + (deltaQ : ℝ) := by norm_num
      _ = (∑' n : ℕ, f n) + ∑ n ∈ Finset.range N, (g n - f n) := by rw [hq, hdelta_cast]
      _ = (∑ n ∈ Finset.range N, g n) + ((∑' n : ℕ, f n) - ∑ n ∈ Finset.range N, f n) := by
        rw [Finset.sum_sub_distrib]
        abel
      _ = (∑ n ∈ Finset.range N, g n) + ∑' n : ℕ, f (n + N) := by rw [htail_f_eq]
      _ = (∑ n ∈ Finset.range N, g n) + ∑' n : ℕ, g (n + N) := by rw [htail_tsum]
      _ = ∑' n : ℕ, g n := by rw [htsum_g]
  · have hg_not : ¬ Summable g := by
      intro hg
      exact hf ((summable_congr_atTop hfg_atTop).2 hg)
    refine ⟨0, ?_⟩
    rw [tsum_eq_zero_of_not_summable hg_not]
    norm_num

@[blueprint "lem:sharp-d-one-base-eq-two"
  (statement := /-- If $\psi$ is the sharp base for $d=1$ in the sense of
    \cref{def:is-sharp-base}, then $\psi=2$. -/)
  (proof := /-- The defining equation in \cref{def:is-sharp-base} is
    $\psi^1=\psi^0+1$. Simplifying the two powers gives $\psi=2$. -/)
  (title := /-- The sharp base for length one -/)
  (latexEnv := "lemma")]
lemma sharp_d_one_base_eq_two {psi : ℝ} (hpsi : is_sharp_base 1 psi) : psi = 2 := by
  have h := hpsi.2.1
  norm_num at h
  exact h

@[blueprint "lem:sharp-d-one-floor-bounds-basic"
  (statement := /-- Let $\psi$ be the sharp base for $d=1$ and let $C>1$. The floor
    endpoints \cref{def:sharp-lower-floor-bound, def:sharp-upper-floor-bound} are positive,
    non-decreasing, and satisfy $\beta_n\le\gamma_n$ for every $n\in\mathbb N$. -/)
  (proof := /-- By \cref{def:is-sharp-base}, $\psi>1$, hence $0\le\psi$ and
    $1\le\psi$. The exponents defining the lower and upper endpoints in
    \cref{def:sharp-lower-floor-bound, def:sharp-upper-floor-bound} are non-negative, so
    $C>1$ implies both powers are at least $1$ and their natural floors are positive. If
    $n\le m$, then $\psi^n\le\psi^m$, $n^2\le m^2$, and $n\le m$, so monotonicity of
    $x\mapsto C^x$ and of the natural floor give monotonicity of both endpoints. The upper
    exponent is the lower exponent plus the non-negative term $n$, so
    $\beta_n\le\gamma_n$ for every $n$. These are exactly the clauses of
    \cref{def:interval-admissible}. -/)
  (title := /-- Basic admissibility for the length-one floor bounds -/)
  (latexEnv := "lemma")]
lemma sharp_d_one_floor_bounds_basic
    {psi C : ℝ}
    (hpsi : is_sharp_base 1 psi)
    (hC : 1 < C) :
    interval_admissible (sharp_lower_floor_bound psi C) (sharp_upper_floor_bound psi C) := by
  rcases hpsi with ⟨hpsi_gt, _, _⟩
  have hC_ge : 1 ≤ C := le_of_lt hC
  have hpsi_ge : 1 ≤ psi := le_of_lt hpsi_gt
  have hpsi_nonneg : 0 ≤ psi := le_trans zero_le_one hpsi_ge
  unfold interval_admissible positive_nat_seq sharp_lower_floor_bound sharp_upper_floor_bound
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    apply Nat.le_floor
    have hpow_nonneg : 0 ≤ psi ^ n := pow_nonneg hpsi_nonneg n
    have hsquare_nonneg : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
    have hexp_nonneg : 0 ≤ psi ^ n + (n : ℝ) ^ 2 + 1 := by nlinarith
    simpa using Real.one_le_rpow hC_ge hexp_nonneg
  · intro n
    apply Nat.le_floor
    have hpow_nonneg : 0 ≤ psi ^ n := pow_nonneg hpsi_nonneg n
    have hsquare_nonneg : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
    have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hexp_nonneg : 0 ≤ psi ^ n + (n : ℝ) ^ 2 + (n : ℝ) + 1 := by nlinarith
    simpa using Real.one_le_rpow hC_ge hexp_nonneg
  · intro n m hnm
    apply Nat.floor_le_floor
    apply (Real.monotone_rpow_of_base_ge_one hC_ge)
    have hpow_le : psi ^ n ≤ psi ^ m := pow_le_pow_right₀ hpsi_ge hnm
    have hnm_real : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    have hsquare_le : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith [sq_nonneg ((m : ℝ) - (n : ℝ))]
    nlinarith
  · intro n m hnm
    apply Nat.floor_le_floor
    apply (Real.monotone_rpow_of_base_ge_one hC_ge)
    have hpow_le : psi ^ n ≤ psi ^ m := pow_le_pow_right₀ hpsi_ge hnm
    have hnm_real : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    have hsquare_le : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith [sq_nonneg ((m : ℝ) - (n : ℝ))]
    nlinarith
  · intro n
    apply Nat.floor_le_floor
    apply (Real.monotone_rpow_of_base_ge_one hC_ge)
    have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith

@[blueprint "lem:sharp-d-one-lower-bound-ge-two-pow-eventually"
  (statement := /-- Let $\psi$ be the sharp base for $d=1$ and let $C>1$. Eventually the
    lower floor endpoint satisfies $2^n\le\beta_n$. -/)
  (proof := /-- Since $\psi>1$ by \cref{def:is-sharp-base}, the linear function
    $(\log_C2)n$ is eventually bounded above by $\psi^n$. Hence $2^n\le C^{\psi^n}$
    eventually. The extra non-negative exponent $n^2+1$ in
    \cref{def:sharp-lower-floor-bound} only increases the power, so the natural floor is
    eventually at least $2^n$. -/)
  (title := /-- Eventual powers of two below the length-one lower bound -/)
  (latexEnv := "lemma")]
lemma sharp_d_one_lower_bound_ge_two_pow_eventually
    {psi C : ℝ}
    (hpsi : is_sharp_base 1 psi)
    (hC : 1 < C) :
    ∀ᶠ n in Filter.atTop, (2 : ℕ) ^ n ≤ sharp_lower_floor_bound psi C n := by
  have hpsi_gt : 1 < psi := hpsi.1
  have hpsi_pos : 0 < psi := zero_lt_one.trans hpsi_gt
  have hC_pos : 0 < C := zero_lt_one.trans hC
  have hC_ge : 1 ≤ C := le_of_lt hC
  have hsmall :=
    (isLittleO_coe_const_pow_of_one_lt (R := ℝ) hpsi_gt).const_mul_left (Real.logb C 2)
  have hevent := hsmall.eventuallyLE
  filter_upwards [hevent] with n hn
  have hpsi_pow_nonneg : 0 ≤ psi ^ n := pow_nonneg (le_of_lt hpsi_pos) n
  have hlog_le : Real.logb C 2 * (n : ℝ) ≤ psi ^ n := by
    have hn' : ‖Real.logb C 2 * (n : ℝ)‖ ≤ psi ^ n := by
      simpa [Real.norm_of_nonneg hpsi_pow_nonneg] using hn
    exact (Real.le_norm_self (Real.logb C 2 * (n : ℝ))).trans hn'
  have htwo_pow_eq : (2 : ℝ) ^ n = C ^ (Real.logb C 2 * (n : ℝ)) := by
    calc
      (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := by
        exact (Real.rpow_natCast (2 : ℝ) n).symm
      _ = (C ^ Real.logb C 2) ^ (n : ℝ) := by
        have hC_ne : C ≠ 1 := ne_of_gt hC
        have hlogb : C ^ Real.logb C (2 : ℝ) = (2 : ℝ) := by
          exact Real.rpow_logb (b := C) (b_pos := hC_pos) (b_ne_one := hC_ne)
            (by norm_num : 0 < (2 : ℝ))
        conv_lhs => rw [← hlogb]
      _ = C ^ (Real.logb C 2 * (n : ℝ)) := by
        rw [← Real.rpow_mul (le_of_lt hC_pos)]
  have htwo_le_cpsi : (2 : ℝ) ^ n ≤ C ^ (psi ^ n) := by
    rw [htwo_pow_eq]
    exact (Real.monotone_rpow_of_base_ge_one hC_ge) hlog_le
  have hexp_le : psi ^ n ≤ psi ^ n + (n : ℝ) ^ 2 + 1 := by
    nlinarith [sq_nonneg (n : ℝ)]
  have htwo_le_cfull : (2 : ℝ) ^ n ≤ C ^ (psi ^ n + (n : ℝ) ^ 2 + 1) :=
    htwo_le_cpsi.trans ((Real.monotone_rpow_of_base_ge_one hC_ge) hexp_le)
  dsimp [sharp_lower_floor_bound]
  have hcast : (((2 : ℕ) ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by
    norm_num
  exact Nat.le_floor (by simpa [hcast] using htwo_le_cfull)

@[blueprint "lem:sharp-d-one-floor-bounds-summable"
  (statement := /-- Let $\psi$ be the sharp base for $d=1$ and let $C>1$. The reciprocal
    weighted window series of length one formed from the lower floor endpoint is summable. -/)
  (proof := /-- By \cref{lem:sharp-d-one-lower-bound-ge-two-pow-eventually}, the lower
    endpoint is eventually at least $2^n$. For length one and all-ones weights,
    \cref{def:weighted-window} is just this endpoint. The reciprocal summand is therefore
    eventually bounded by $(2^{-1})^n$, and comparison with the summable geometric series
    gives the claim. -/)
  (title := /-- Summability for the length-one lower floor endpoint -/)
  (latexEnv := "lemma")]
lemma sharp_d_one_floor_bounds_summable
    {psi C : ℝ}
    (hpsi : is_sharp_base 1 psi)
    (hC : 1 < C) :
    Summable
      (fun n : ℕ =>
        (weighted_window 1 (fun _ : Fin 1 => 1) (sharp_lower_floor_bound psi C) n)⁻¹) := by
  have hgeom : Summable (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) := by
    exact summable_geometric_of_abs_lt_one (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [sharp_d_one_lower_bound_ge_two_pow_eventually hpsi hC] with n hbeta_nat
  have hbeta : (2 : ℝ) ^ n ≤ (sharp_lower_floor_bound psi C n : ℝ) := by
    exact_mod_cast hbeta_nat
  let W : ℝ := weighted_window 1 (fun _ : Fin 1 => 1) (sharp_lower_floor_bound psi C) n
  have hW_eq : W = (sharp_lower_floor_bound psi C n : ℝ) := by
    simp [W, weighted_window]
  have htwo_pos : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hW_pos : 0 < W := by
    rw [hW_eq]
    exact htwo_pos.trans_le hbeta
  have hW_inv_nonneg : 0 ≤ W⁻¹ := inv_nonneg.mpr (le_of_lt hW_pos)
  have hinv_le : W⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ := by
    exact (inv_le_inv₀ hW_pos htwo_pos).2 (by simpa [hW_eq] using hbeta)
  have hnorm : ‖W⁻¹‖ = W⁻¹ := Real.norm_of_nonneg hW_inv_nonneg
  calc
    ‖(weighted_window 1 (fun _ : Fin 1 => 1) (sharp_lower_floor_bound psi C) n)⁻¹‖ = W⁻¹ := by
      simpa [W] using hnorm
    _ ≤ ((2 : ℝ) ^ n)⁻¹ := hinv_le
    _ = ((2 : ℝ)⁻¹) ^ n := by
      rw [inv_pow]

@[blueprint "lem:sharp-d-one-floor-bounds-separated"
  (statement := /-- Let $\psi$ be the sharp base for $d=1$ and let $C>1$. The lower and
    upper floor endpoints satisfy $\beta_n/\gamma_n\to0$. -/)
  (proof := /-- As in \cref{def:sharp-lower-floor-bound, def:sharp-upper-floor-bound}, write
    the upper exponent as the lower exponent plus $n$. The numerator is at most the lower
    power. Eventually the upper power is at least $2$, so the natural floor in the
    denominator is at least one half of the upper power. Hence the ratio is eventually at
    most $2C^{-n}$, which tends to $0$ because $C>1$. The squeeze theorem gives the result. -/)
  (title := /-- Separation of the length-one floor endpoints -/)
  (latexEnv := "lemma")]
lemma sharp_d_one_floor_bounds_separated
    {psi C : ℝ}
    (hpsi : is_sharp_base 1 psi)
    (hC : 1 < C) :
    Filter.Tendsto
      (fun n : ℕ =>
        (sharp_lower_floor_bound psi C n : ℝ) /
          (sharp_upper_floor_bound psi C n : ℝ)) Filter.atTop (𝓝 0) := by
  have hC_pos : 0 < C := lt_trans zero_lt_one hC
  have hpsi_pos : 0 < psi := lt_trans zero_lt_one hpsi.1
  have hgeo_base_nonneg : 0 ≤ C⁻¹ := inv_nonneg.mpr hC_pos.le
  have hgeo_base_lt_one : C⁻¹ < 1 := inv_lt_one_of_one_lt₀ hC
  have hgeo_pow : Filter.Tendsto (fun n : ℕ => (C⁻¹) ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hgeo_base_nonneg hgeo_base_lt_one
  have hgeo : Filter.Tendsto (fun n : ℕ => 2 * (C⁻¹) ^ n) Filter.atTop (𝓝 0) := by
    simpa using hgeo_pow.const_mul 2
  have hnonneg :
      ∀ᶠ n : ℕ in Filter.atTop,
        0 ≤ (sharp_lower_floor_bound psi C n : ℝ) /
          (sharp_upper_floor_bound psi C n : ℝ) :=
    Filter.Eventually.of_forall fun n => div_nonneg (by positivity) (by positivity)
  have hpow_large : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ C ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt hC).eventually_ge_atTop 2
  have hupper_bound :
      ∀ᶠ n : ℕ in Filter.atTop,
        (sharp_lower_floor_bound psi C n : ℝ) /
            (sharp_upper_floor_bound psi C n : ℝ) ≤ 2 * (C⁻¹) ^ n := by
    filter_upwards [hpow_large] with n hnCpow
    let lowerExp : ℝ := psi ^ n + (n : ℝ) ^ 2 + 1
    let upperExp : ℝ := psi ^ n + (n : ℝ) ^ 2 + (n : ℝ) + 1
    have hlower_pos : 0 < C ^ lowerExp := Real.rpow_pos_of_pos hC_pos lowerExp
    have hupper_pos : 0 < C ^ upperExp := Real.rpow_pos_of_pos hC_pos upperExp
    have hupper_ge_nat_exp : (n : ℝ) ≤ upperExp := by
      have hpsi_pow_nonneg : 0 ≤ psi ^ n := pow_nonneg hpsi_pos.le n
      have hn_sq_nonneg : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
      dsimp [upperExp]
      nlinarith
    have hCpow_le_upper : C ^ n ≤ C ^ upperExp := by
      calc
        C ^ n = C ^ (n : ℝ) := by rw [Real.rpow_natCast]
        _ ≤ C ^ upperExp := Real.rpow_le_rpow_of_exponent_le hC.le hupper_ge_nat_exp
    have hupper_ge_two : (2 : ℝ) ≤ C ^ upperExp := hnCpow.trans hCpow_le_upper
    have hfloor_upper_lower : C ^ upperExp / 2 ≤ (Nat.floor (C ^ upperExp) : ℝ) := by
      have hlt : C ^ upperExp < (Nat.floor (C ^ upperExp) : ℝ) + 1 :=
        Nat.lt_floor_add_one (C ^ upperExp)
      have hstrict : C ^ upperExp / 2 < (Nat.floor (C ^ upperExp) : ℝ) := by
        nlinarith
      exact le_of_lt hstrict
    have hfloor_num : (Nat.floor (C ^ lowerExp) : ℝ) ≤ C ^ lowerExp :=
      Nat.floor_le hlower_pos.le
    have hhalf_pos : 0 < C ^ upperExp / 2 := by positivity
    have hden_nonneg : 0 ≤ (Nat.floor (C ^ upperExp) : ℝ) := by positivity
    have hratio_le :
        (Nat.floor (C ^ lowerExp) : ℝ) / (Nat.floor (C ^ upperExp) : ℝ) ≤
          C ^ lowerExp / (C ^ upperExp / 2) :=
      (div_le_div_of_nonneg_right hfloor_num hden_nonneg).trans
        (div_le_div_of_nonneg_left hlower_pos.le hhalf_pos hfloor_upper_lower)
    have hpow_ratio : C ^ lowerExp / (C ^ upperExp / 2) = 2 * (C⁻¹) ^ n := by
      have hupper_eq : upperExp = lowerExp + (n : ℝ) := by
        dsimp [upperExp, lowerExp]
        ring
      have hpow_upper : C ^ upperExp = C ^ lowerExp * C ^ n := by
        calc
          C ^ upperExp = C ^ (lowerExp + (n : ℝ)) := by rw [hupper_eq]
          _ = C ^ lowerExp * C ^ (n : ℝ) := Real.rpow_add hC_pos lowerExp (n : ℝ)
          _ = C ^ lowerExp * C ^ n := by rw [Real.rpow_natCast]
      rw [hpow_upper, inv_pow]
      have hlower_ne : C ^ lowerExp ≠ 0 := hlower_pos.ne'
      have hnatpow_ne : C ^ n ≠ 0 := pow_ne_zero n hC_pos.ne'
      field_simp [hlower_ne, hnatpow_ne]
    have htarget :
        (Nat.floor (C ^ lowerExp) : ℝ) / (Nat.floor (C ^ upperExp) : ℝ) ≤
          2 * (C⁻¹) ^ n := by
      exact hratio_le.trans_eq hpow_ratio
    simpa [sharp_lower_floor_bound, sharp_upper_floor_bound, lowerExp, upperExp] using htarget
  exact squeeze_zero' hnonneg hupper_bound hgeo

@[blueprint "lem:sharp-d-one-floor-bounds-successive-separated"
  (statement := /-- Let $\psi$ be the sharp base for $d=1$ and let $C>1$. Eventually the
    upper endpoint at $n$ is strictly below the lower endpoint at $n+1$. -/)
  (proof := /-- By \cref{lem:sharp-d-one-base-eq-two}, $\psi=2$. The next lower exponent
    exceeds the current upper exponent by $2^n+n+1$. Since $C>1$, eventually
    $C^{2^n+n+1}\ge2$. Hence the next lower power is at least the current upper power plus
    $1$. The standard floor estimates then give
    $\gamma_n<\beta_{n+1}$ eventually. -/)
  (title := /-- Eventual strict separation of successive floor intervals -/)
  (latexEnv := "lemma")]
lemma sharp_d_one_floor_bounds_successive_separated
    {psi C : ℝ}
    (hpsi : is_sharp_base 1 psi)
    (hC : 1 < C) :
    ∀ᶠ n in Filter.atTop,
      sharp_upper_floor_bound psi C n < sharp_lower_floor_bound psi C (n + 1) := by
  have hpsi_two := sharp_d_one_base_eq_two hpsi
  subst psi
  have hC_pos : 0 < C := zero_lt_one.trans hC
  have hC_ge : 1 ≤ C := le_of_lt hC
  have hpow_large : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ C ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt hC).eventually_ge_atTop 2
  filter_upwards [hpow_large] with n hnCpow
  let upperExp : ℝ := (2 : ℝ) ^ n + (n : ℝ) ^ 2 + (n : ℝ) + 1
  let nextExp : ℝ := (2 : ℝ) ^ (n + 1) + ((n + 1 : ℕ) : ℝ) ^ 2 + 1
  let gap : ℝ := (2 : ℝ) ^ n + (n : ℝ) + 1
  have hgap_ge_n : (n : ℝ) ≤ gap := by
    have hpow_nonneg : 0 ≤ (2 : ℝ) ^ n := pow_nonneg (by norm_num) n
    dsimp [gap]
    nlinarith
  have hgap_large : (2 : ℝ) ≤ C ^ gap := by
    calc
      (2 : ℝ) ≤ C ^ n := hnCpow
      _ = C ^ (n : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ C ^ gap := (Real.monotone_rpow_of_base_ge_one hC_ge) hgap_ge_n
  have hupper_nonneg : 0 ≤ upperExp := by
    have hpow_nonneg : 0 ≤ (2 : ℝ) ^ n := pow_nonneg (by norm_num) n
    have hsquare_nonneg : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
    have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp [upperExp]
    nlinarith
  have hupper_ge_one : 1 ≤ C ^ upperExp := Real.one_le_rpow hC_ge hupper_nonneg
  have hnext_eq : nextExp = upperExp + gap := by
    dsimp [nextExp, upperExp, gap]
    rw [pow_succ]
    push_cast
    ring_nf
  have hpow_next : C ^ nextExp = C ^ upperExp * C ^ gap := by
    rw [hnext_eq, Real.rpow_add hC_pos]
  have hupper_plus_one : C ^ upperExp + 1 ≤ C ^ nextExp := by
    rw [hpow_next]
    have htwice : C ^ upperExp + 1 ≤ C ^ upperExp * 2 := by nlinarith
    have hmul : C ^ upperExp * 2 ≤ C ^ upperExp * C ^ gap :=
      mul_le_mul_of_nonneg_left hgap_large (le_of_lt (Real.rpow_pos_of_pos hC_pos upperExp))
    exact htwice.trans hmul
  have hfloor_upper_le : (Nat.floor (C ^ upperExp) : ℝ) ≤ C ^ upperExp :=
    Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hC_pos upperExp))
  have hfloor_next_gt : C ^ nextExp - 1 < (Nat.floor (C ^ nextExp) : ℝ) :=
    Nat.sub_one_lt_floor (C ^ nextExp)
  have hcast_lt : (Nat.floor (C ^ upperExp) : ℝ) < (Nat.floor (C ^ nextExp) : ℝ) := by
    linarith
  have hnat_lt : Nat.floor (C ^ upperExp) < Nat.floor (C ^ nextExp) := by
    exact_mod_cast hcast_lt
  simpa [sharp_upper_floor_bound, sharp_lower_floor_bound, upperExp, nextExp] using hnat_lt

@[blueprint "lem:sharp-d-one-floor-condition-diverges"
  (statement := /-- Let $\psi$ be the sharp base for $d=1$ and let $C>1$. The negative
    interval-construction term for the all-ones length-one floor intervals tends to infinity. -/)
  (proof := /-- By \cref{lem:sharp-d-one-base-eq-two}, $\psi=2$. The length-one term in
    \cref{def:negative-condition-term} is $\beta_n^2/\beta_{n+1}$. The positivity supplied by
    \cref{lem:sharp-d-one-floor-bounds-basic} and the usual floor estimates give, eventually,
    $\beta_n\ge C^{2^n+n^2+1}/2$ and
    $\beta_{n+1}\le C^{2^{n+1}+(n+1)^2+1}$. Therefore the term is eventually bounded below by
    $\frac14 C^{n^2-2n}$, which dominates $\frac14 C^n$ for all sufficiently large $n$ and
    hence tends to infinity. -/)
  (title := /-- Divergence of the length-one negative condition -/)
  (latexEnv := "lemma")]
lemma sharp_d_one_floor_condition_diverges
    {psi C : ℝ}
    (hpsi : is_sharp_base 1 psi)
    (hC : 1 < C) :
    Filter.Tendsto
      (negative_condition_term 1 (fun _ : Fin 1 => 1)
        (sharp_lower_floor_bound psi C) (sharp_upper_floor_bound psi C))
      Filter.atTop Filter.atTop := by
  have hbeta_pos_seq : positive_nat_seq (sharp_lower_floor_bound psi C) :=
    (sharp_d_one_floor_bounds_basic hpsi hC).1
  have hpsi_two := sharp_d_one_base_eq_two hpsi
  subst psi
  have hC_pos : 0 < C := zero_lt_one.trans hC
  have hC_ge : 1 ≤ C := le_of_lt hC
  have hpow_atTop : Filter.Tendsto (fun n : ℕ => C ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hC
  have hquarter_atTop :
      Filter.Tendsto (fun n : ℕ => (4 : ℝ)⁻¹ * C ^ n) Filter.atTop Filter.atTop := by
    exact (Filter.tendsto_const_mul_atTop_of_pos (by norm_num : 0 < (4 : ℝ)⁻¹)).2 hpow_atTop
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hquarter_atTop
  have hpow_large : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ C ^ n :=
    hpow_atTop.eventually_ge_atTop 2
  filter_upwards [hpow_large, Filter.eventually_ge_atTop (3 : ℕ)] with n hnCpow hn3
  let lowerExp : ℝ := (2 : ℝ) ^ n + (n : ℝ) ^ 2 + 1
  let nextExp : ℝ := (2 : ℝ) ^ (n + 1) + ((n + 1 : ℕ) : ℝ) ^ 2 + 1
  let diff : ℝ := (n : ℝ) ^ 2 - 2 * (n : ℝ)
  let B : ℝ := (sharp_lower_floor_bound 2 C n : ℝ)
  let D : ℝ := (sharp_lower_floor_bound 2 C (n + 1) : ℝ)
  have hfloor_half : ∀ {x : ℝ}, 2 ≤ x → x / 2 ≤ (Nat.floor x : ℝ) := by
    intro x hx
    have hlt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
    have hstrict : x / 2 < (Nat.floor x : ℝ) := by nlinarith
    exact le_of_lt hstrict
  have hlower_ge_n : (n : ℝ) ≤ lowerExp := by
    have hpow_nonneg : 0 ≤ (2 : ℝ) ^ n := pow_nonneg (by norm_num) n
    have hsquare_nonneg : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
    dsimp [lowerExp]
    nlinarith
  have hC_lower_large : (2 : ℝ) ≤ C ^ lowerExp := by
    calc
      (2 : ℝ) ≤ C ^ n := hnCpow
      _ = C ^ (n : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ C ^ lowerExp := (Real.monotone_rpow_of_base_ge_one hC_ge) hlower_ge_n
  have hB_lower : C ^ lowerExp / 2 ≤ B := by
    dsimp [B, sharp_lower_floor_bound, lowerExp]
    exact hfloor_half hC_lower_large
  have hD_upper : D ≤ C ^ nextExp := by
    dsimp [D, sharp_lower_floor_bound, nextExp]
    exact Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hC_pos nextExp))
  have hB_pos : 0 < B := by
    dsimp [B]
    exact_mod_cast hbeta_pos_seq n
  have hD_pos : 0 < D := by
    dsimp [D]
    exact_mod_cast hbeta_pos_seq (n + 1)
  have hdiff_eq : 2 * lowerExp - nextExp = diff := by
    dsimp [lowerExp, nextExp, diff]
    rw [pow_succ]
    push_cast
    ring_nf
  have hdiff_ge_n : (n : ℝ) ≤ diff := by
    have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn3_real : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hprod : 0 ≤ (n : ℝ) * ((n : ℝ) - 3) := mul_nonneg hn_nonneg (sub_nonneg.mpr hn3_real)
    dsimp [diff]
    nlinarith
  have hC_n_le_diff : C ^ n ≤ C ^ diff := by
    calc
      C ^ n = C ^ (n : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ C ^ diff := (Real.monotone_rpow_of_base_ge_one hC_ge) hdiff_ge_n
  have hquarter_le_diff : (4 : ℝ)⁻¹ * C ^ n ≤ (4 : ℝ)⁻¹ * C ^ diff :=
    mul_le_mul_of_nonneg_left hC_n_le_diff (by norm_num)
  have hpow_square : (C ^ lowerExp) ^ 2 = C ^ (2 * lowerExp) := by
    calc
      (C ^ lowerExp) ^ 2 = C ^ lowerExp * C ^ lowerExp := by ring
      _ = C ^ (lowerExp + lowerExp) := by rw [← Real.rpow_add hC_pos]
      _ = C ^ (2 * lowerExp) := by ring_nf
  have hpow_prod : C ^ (2 * lowerExp) = C ^ nextExp * C ^ diff := by
    rw [← Real.rpow_add hC_pos]
    congr 1
    linarith
  have hmain_eq :
      (C ^ lowerExp / 2) ^ 2 / C ^ nextExp = (4 : ℝ)⁻¹ * C ^ diff := by
    have hnext_pos : 0 < C ^ nextExp := Real.rpow_pos_of_pos hC_pos nextExp
    calc
      (C ^ lowerExp / 2) ^ 2 / C ^ nextExp = ((C ^ lowerExp) ^ 2 / 4) / C ^ nextExp := by ring
      _ = (C ^ (2 * lowerExp) / 4) / C ^ nextExp := by rw [hpow_square]
      _ = ((C ^ nextExp * C ^ diff) / 4) / C ^ nextExp := by rw [hpow_prod]
      _ = (4 : ℝ)⁻¹ * C ^ diff := by
        field_simp [hnext_pos.ne']
  have hL_nonneg : 0 ≤ C ^ lowerExp / 2 := by positivity
  have hB_nonneg : 0 ≤ B := le_of_lt hB_pos
  have hL2_le_B2 : (C ^ lowerExp / 2) ^ 2 ≤ B ^ 2 := by
    have hsub_nonneg : 0 ≤ B - C ^ lowerExp / 2 := sub_nonneg.mpr hB_lower
    have hsum_nonneg : 0 ≤ B + C ^ lowerExp / 2 := add_nonneg hB_nonneg hL_nonneg
    have hprod_nonneg : 0 ≤ (B - C ^ lowerExp / 2) * (B + C ^ lowerExp / 2) :=
      mul_nonneg hsub_nonneg hsum_nonneg
    nlinarith
  have hdiv1 : (C ^ lowerExp / 2) ^ 2 / C ^ nextExp ≤ B ^ 2 / C ^ nextExp :=
    div_le_div_of_nonneg_right hL2_le_B2 (le_of_lt (Real.rpow_pos_of_pos hC_pos nextExp))
  have hdiv2 : B ^ 2 / C ^ nextExp ≤ B ^ 2 / D :=
    div_le_div_of_nonneg_left (sq_nonneg B) hD_pos hD_upper
  have hmain_lower : (C ^ lowerExp / 2) ^ 2 / C ^ nextExp ≤ B ^ 2 / D := hdiv1.trans hdiv2
  have hterm_eq :
      negative_condition_term 1 (fun _ : Fin 1 => 1)
          (sharp_lower_floor_bound 2 C) (sharp_upper_floor_bound 2 C) n = B ^ 2 / D := by
    simp [negative_condition_term, B, D, pow_two, div_eq_mul_inv, mul_assoc, mul_comm]
  calc
    (4 : ℝ)⁻¹ * C ^ n ≤ (4 : ℝ)⁻¹ * C ^ diff := hquarter_le_diff
    _ = (C ^ lowerExp / 2) ^ 2 / C ^ nextExp := hmain_eq.symm
    _ ≤ B ^ 2 / D := hmain_lower
    _ = negative_condition_term 1 (fun _ : Fin 1 => 1)
        (sharp_lower_floor_bound 2 C) (sharp_upper_floor_bound 2 C) n := hterm_eq.symm

@[blueprint "lem:sharp-d-one-floor-normalized-squeeze"
  (statement := /-- Let $\psi$ be the sharp base for $d=1$ and let $C>1$. Every sequence
    lying between the lower and upper floor endpoints has normalized growth limit $C$. -/)
  (proof := /-- By \cref{def:is-sharp-base}, $\psi>1$. The lower endpoint in
    \cref{def:sharp-lower-floor-bound} is eventually at least $C^{\psi^n}$ after the floor
    error is absorbed by the $n^2+1$ exponent. The upper endpoint in
    \cref{def:sharp-upper-floor-bound} is at most $C^{\psi^n+n^2+n+1}$. Raising the two
    bounds to the exponent $(\psi^n)^{-1}$ gives an eventual lower bound $C$ and an upper
    bound tending to $C$, because $n^2/\psi^n$, $n/\psi^n$, and $1/\psi^n$ all tend to
    $0$. The squeeze theorem proves the desired limit. -/)
  (title := /-- Normalized squeeze for the length-one floor intervals -/)
  (latexEnv := "lemma")]
lemma sharp_d_one_floor_normalized_squeeze
    {psi C : ℝ}
    (hpsi : is_sharp_base 1 psi)
    (hC : 1 < C) :
    ∀ a : ℕ → ℕ,
      (∀ n : ℕ,
        sharp_lower_floor_bound psi C n ≤ a n ∧
          a n ≤ sharp_upper_floor_bound psi C n) →
        Filter.Tendsto (fun n : ℕ => normalized_by psi a n) Filter.atTop (𝓝 C) := by
  intro a ha
  rcases hpsi with ⟨hpsi_gt, _, _⟩
  have hpsi_pos : 0 < psi := lt_trans zero_lt_one hpsi_gt
  have hC_pos : 0 < C := lt_trans zero_lt_one hC
  have hC_nonneg : 0 ≤ C := le_of_lt hC_pos
  let upperExp : ℕ → ℝ := fun n =>
    1 + ((n : ℝ) ^ 2 / psi ^ n + ((n : ℝ) / psi ^ n + 1 / psi ^ n))
  let upper : ℕ → ℝ := fun n => C ^ upperExp n
  have hquad :
      Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / psi ^ n) Filter.atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 2 hpsi_gt
  have hlin :
      Filter.Tendsto (fun n : ℕ => (n : ℝ) / psi ^ n) Filter.atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hpsi_gt
  have hone :
      Filter.Tendsto (fun n : ℕ => (1 : ℝ) / psi ^ n) Filter.atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 hpsi_gt
  have hUpperExp : Filter.Tendsto upperExp Filter.atTop (𝓝 1) := by
    dsimp [upperExp]
    simpa using (tendsto_const_nhds.add (hquad.add (hlin.add hone)))
  have hUpper : Filter.Tendsto upper Filter.atTop (𝓝 C) := by
    have hcont : ContinuousAt (fun y : ℝ => C ^ y) 1 :=
      Real.continuousAt_const_rpow (ne_of_gt hC_pos)
    simpa [upper, Real.rpow_one] using hcont.tendsto.comp hUpperExp
  have htwo_poly : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ C ^ ((n : ℝ) ^ 2 + 1) := by
    have hpow_atTop : Filter.Tendsto (fun n : ℕ => C ^ n) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hC
    have hpow_ge_two : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ C ^ n :=
      hpow_atTop.eventually_ge_atTop 2
    filter_upwards [hpow_ge_two] with n hn
    have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 + 1 := by
      nlinarith [sq_nonneg ((n : ℝ) - (1 / 2 : ℝ))]
    calc
      (2 : ℝ) ≤ C ^ n := hn
      _ = C ^ (n : ℝ) := by
        rw [Real.rpow_natCast]
      _ ≤ C ^ ((n : ℝ) ^ 2 + 1) :=
        (Real.rpow_le_rpow_left_iff hC).2 hn_le
  have hlower_floor :
      ∀ᶠ n : ℕ in Filter.atTop,
        C ^ (psi ^ n) ≤ (sharp_lower_floor_bound psi C n : ℝ) := by
    filter_upwards [htwo_poly] with n htwo
    dsimp [sharp_lower_floor_bound]
    have hpsi_pow_pos : 0 < psi ^ n := pow_pos hpsi_pos n
    have hC_psi_ge_one : 1 ≤ C ^ (psi ^ n) := by
      simpa using
        (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt hC)
          (le_of_lt hpsi_pow_pos))
    have hsum_le_twice : C ^ (psi ^ n) + 1 ≤ C ^ (psi ^ n) * 2 := by
      nlinarith [hC_psi_ge_one]
    have hmul_le :
        C ^ (psi ^ n) * 2 ≤ C ^ (psi ^ n) * C ^ ((n : ℝ) ^ 2 + 1) := by
      exact mul_le_mul_of_nonneg_left htwo (le_of_lt (Real.rpow_pos_of_pos hC_pos (psi ^ n)))
    have hpow_add :
        C ^ (psi ^ n) * C ^ ((n : ℝ) ^ 2 + 1) =
          C ^ (psi ^ n + (n : ℝ) ^ 2 + 1) := by
      rw [← Real.rpow_add hC_pos]
      ring_nf
    have hfloor_arg : C ^ (psi ^ n) + 1 ≤ C ^ (psi ^ n + (n : ℝ) ^ 2 + 1) := by
      calc
        C ^ (psi ^ n) + 1 ≤ C ^ (psi ^ n) * 2 := hsum_le_twice
        _ ≤ C ^ (psi ^ n) * C ^ ((n : ℝ) ^ 2 + 1) := hmul_le
        _ = C ^ (psi ^ n + (n : ℝ) ^ 2 + 1) := hpow_add
    have hfloor_lt :
        C ^ (psi ^ n + (n : ℝ) ^ 2 + 1) - 1 <
          (Nat.floor (C ^ (psi ^ n + (n : ℝ) ^ 2 + 1)) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hbase_le_sub :
        C ^ (psi ^ n) ≤ C ^ (psi ^ n + (n : ℝ) ^ 2 + 1) - 1 := by
      linarith
    exact le_of_lt (lt_of_le_of_lt hbase_le_sub hfloor_lt)
  have hlower_norm : ∀ᶠ n : ℕ in Filter.atTop, C ≤ normalized_by psi a n := by
    filter_upwards [hlower_floor] with n hlower
    have hpsi_pow_pos : 0 < psi ^ n := pow_pos hpsi_pos n
    have hpsi_pow_ne : psi ^ n ≠ 0 := ne_of_gt hpsi_pow_pos
    have hha : (sharp_lower_floor_bound psi C n : ℝ) ≤ (a n : ℝ) := by
      exact_mod_cast (ha n).1
    have hbase_le : C ^ (psi ^ n) ≤ (a n : ℝ) := le_trans hlower hha
    have hpow_le :
        (C ^ (psi ^ n)) ^ ((psi ^ n)⁻¹ : ℝ) ≤
          (a n : ℝ) ^ ((psi ^ n)⁻¹ : ℝ) :=
      Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos hC_pos (psi ^ n))) hbase_le
        (inv_nonneg.mpr (le_of_lt hpsi_pow_pos))
    have hleft : (C ^ (psi ^ n)) ^ ((psi ^ n)⁻¹ : ℝ) = C := by
      rw [← Real.rpow_mul hC_nonneg]
      have hmul : psi ^ n * (psi ^ n)⁻¹ = (1 : ℝ) := by
        exact mul_inv_cancel₀ hpsi_pow_ne
      rw [hmul, Real.rpow_one]
    simpa [normalized_by, hleft] using hpow_le
  have hupper_norm : ∀ᶠ n : ℕ in Filter.atTop, normalized_by psi a n ≤ upper n := by
    refine Filter.Eventually.of_forall ?_
    intro n
    have hpsi_pow_pos : 0 < psi ^ n := pow_pos hpsi_pos n
    have hpsi_pow_ne : psi ^ n ≠ 0 := ne_of_gt hpsi_pow_pos
    have ha_upper : (a n : ℝ) ≤ (sharp_upper_floor_bound psi C n : ℝ) := by
      exact_mod_cast (ha n).2
    have hfloor_upper :
        (sharp_upper_floor_bound psi C n : ℝ) ≤
          C ^ (psi ^ n + (n : ℝ) ^ 2 + (n : ℝ) + 1) := by
      dsimp [sharp_upper_floor_bound]
      exact Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hC_pos _))
    have hbase_le :
        (a n : ℝ) ≤ C ^ (psi ^ n + (n : ℝ) ^ 2 + (n : ℝ) + 1) :=
      le_trans ha_upper hfloor_upper
    have ha_nonneg : 0 ≤ (a n : ℝ) := by
      exact_mod_cast Nat.zero_le (a n)
    have hpow_le :
        (a n : ℝ) ^ ((psi ^ n)⁻¹ : ℝ) ≤
          (C ^ (psi ^ n + (n : ℝ) ^ 2 + (n : ℝ) + 1)) ^ ((psi ^ n)⁻¹ : ℝ) :=
      Real.rpow_le_rpow ha_nonneg hbase_le (inv_nonneg.mpr (le_of_lt hpsi_pow_pos))
    have hright :
        (C ^ (psi ^ n + (n : ℝ) ^ 2 + (n : ℝ) + 1)) ^ ((psi ^ n)⁻¹ : ℝ) =
          upper n := by
      dsimp [upper, upperExp]
      rw [← Real.rpow_mul hC_nonneg]
      congr 1
      field_simp [hpsi_pow_ne]
      ring
    simpa [normalized_by, hright] using hpow_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper hlower_norm hupper_norm

@[blueprint "lem:sharp-d-one-strictify-interval-witness"
  (statement := /-- Let $\psi$ be the sharp base for $d=1$ and let $C>1$. Suppose a positive
    sequence lies in the length-one floor intervals and has rational all-ones weighted
    series. Then after modifying only finitely many initial terms one obtains a positive
    strictly increasing sequence with normalized limit $C$ and rational length-one
    unweighted reciprocal series. -/)
  (proof := /-- The normalized limit for the original sequence follows from
    \cref{lem:sharp-d-one-floor-normalized-squeeze}. By
    \cref{lem:sharp-d-one-lower-bound-ge-two-pow-eventually}, the lower endpoints
    eventually dominate the index $n$, and by
    \cref{lem:sharp-d-one-floor-bounds-successive-separated}, the intervals are eventually
    strictly ordered from one index to the next. Choose a common tail where both facts hold
    and replace the finite prefix by $1,2,\ldots,N$. The resulting sequence is positive and
    strictly increasing, agrees with the original sequence on the tail, and therefore has the
    same normalized limit. Its weighted rationality is preserved by
    \cref{lem:finite-prefix-modification-preserves-rationality}; finally
    \cref{lem:weighted-series-ones-eq-unweighted} identifies the all-ones weighted series
    with the length-one unweighted series. -/)
  (title := /-- Strictifying a length-one interval witness -/)
  (latexEnv := "lemma")]
lemma sharp_d_one_strictify_interval_witness
    {psi C : ℝ}
    (hpsi : is_sharp_base 1 psi)
    (hC : 1 < C)
    {a : ℕ → ℕ}
    (ha_pos : positive_nat_seq a)
    (ha_bounds : ∀ n : ℕ,
      sharp_lower_floor_bound psi C n ≤ a n ∧ a n ≤ sharp_upper_floor_bound psi C n)
    (hrat : rational_real (weighted_series 1 (fun _ : Fin 1 => 1) a (fun _ : ℕ => 1))) :
    ∃ a' : ℕ → ℕ,
      positive_nat_seq a' ∧ StrictMono a' ∧
      Filter.Tendsto (fun n : ℕ => normalized_by psi a' n) Filter.atTop (𝓝 C) ∧
      rational_real (unweighted_series 1 a') := by
  classical
  have hlim_a := sharp_d_one_floor_normalized_squeeze hpsi hC a ha_bounds
  rcases Filter.eventually_atTop.1 (sharp_d_one_lower_bound_ge_two_pow_eventually hpsi hC) with
    ⟨Nlarge, hlarge0⟩
  rcases Filter.eventually_atTop.1 (sharp_d_one_floor_bounds_successive_separated hpsi hC) with
    ⟨Nsep, hsep0⟩
  let N : ℕ := max Nlarge Nsep
  have hlarge : ∀ n : ℕ, N ≤ n → n < sharp_lower_floor_bound psi C n := by
    intro n hn
    have htwo : (2 : ℕ) ^ n ≤ sharp_lower_floor_bound psi C n :=
      hlarge0 n ((Nat.le_max_left Nlarge Nsep).trans hn)
    exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self htwo
  have hsep : ∀ n : ℕ, N ≤ n → sharp_upper_floor_bound psi C n < sharp_lower_floor_bound psi C (n + 1) := by
    intro n hn
    exact hsep0 n ((Nat.le_max_right Nlarge Nsep).trans hn)
  let a' : ℕ → ℕ := fun n => if n < N then n + 1 else a n
  have htail : ∃ M : ℕ, ∀ n : ℕ, M ≤ n → a' n = a n := by
    refine ⟨N, ?_⟩
    intro n hn
    simp [a', not_lt_of_ge hn]
  have ha'_pos : positive_nat_seq a' := by
    intro n
    by_cases hn : n < N
    · simp [a', hn]
    · simpa [a', hn] using ha_pos n
  have ha'_mono : StrictMono a' := by
    apply strictMono_nat_of_lt_succ
    intro n
    by_cases hsucc : n + 1 < N
    · have hn : n < N := Nat.lt_trans (Nat.lt_succ_self n) hsucc
      simp [a', hn, hsucc]
    · by_cases hn : n < N
      · have hN_le_succ : N ≤ n + 1 := le_of_not_gt hsucc
        have hlarge_succ : n + 1 < a (n + 1) :=
          lt_of_lt_of_le (hlarge (n + 1) hN_le_succ) (ha_bounds (n + 1)).1
        simp [a', hn, hsucc]
        exact hlarge_succ
      · have hN_le_n : N ≤ n := le_of_not_gt hn
        have htail_n : a' n = a n := by simp [a', hn]
        have htail_succ : a' (n + 1) = a (n + 1) := by simp [a', hsucc]
        rw [htail_n, htail_succ]
        exact lt_of_le_of_lt (ha_bounds n).2 (lt_of_lt_of_le (hsep n hN_le_n) (ha_bounds (n + 1)).1)
  have hlim_a' : Filter.Tendsto (fun n : ℕ => normalized_by psi a' n) Filter.atTop (𝓝 C) := by
    have heq : (fun n : ℕ => normalized_by psi a n) =ᶠ[Filter.atTop]
        (fun n : ℕ => normalized_by psi a' n) := by
      refine Filter.eventually_atTop.2 ⟨N, ?_⟩
      intro n hn
      simp [normalized_by, a', not_lt_of_ge hn]
    exact hlim_a.congr' heq
  have hrat_weighted' : rational_real (weighted_series 1 (fun _ : Fin 1 => 1) a' (fun _ : ℕ => 1)) :=
    finite_prefix_modification_preserves_rationality (d := 1) (w := fun _ : Fin 1 => 1)
      ha_pos ha'_pos htail hrat
  have hrat_unweighted : rational_real (unweighted_series 1 a') := by
    simpa [weighted_series_ones_eq_unweighted] using hrat_weighted'
  exact ⟨a', ha'_pos, ha'_mono, hlim_a', hrat_unweighted⟩

@[blueprint "lem:sharp-d-one-sylvester-source"
  (statement := /-- Let $\psi$ be the sharp base for $d=1$, and let $C>1$. There exists a
    strictly increasing positive integer sequence $a_n$ such that
    $a_n^{1/\psi^n}\to C$ and the length-one reciprocal series
    $\sum_{n\ge0}1/a_n$ is a rational real number. -/)
  (proof := /-- Let $\beta_n$ and $\gamma_n$ be the lower and upper sharp floor bounds from
    \cref{def:sharp-lower-floor-bound, def:sharp-upper-floor-bound}. The all-ones weight
    vector has positive last weight by \cref{lem:sharp-weights-are-one-fit-general}. The
    admissibility, summability, endpoint separation, and negative-growth hypotheses for these
    length-one intervals are supplied by
    \cref{lem:sharp-d-one-floor-bounds-basic, lem:sharp-d-one-floor-bounds-summable,
    lem:sharp-d-one-floor-bounds-separated, lem:sharp-d-one-floor-condition-diverges}.
    Applying \cref{lem:negative-interval-construction} gives a positive sequence inside the
    intervals whose all-ones weighted series is rational. Finally,
    \cref{lem:sharp-d-one-strictify-interval-witness} modifies only a finite prefix and
    returns a positive strictly increasing sequence with normalized limit $C$ and rational
    length-one unweighted reciprocal series. -/)
  (title := /-- Source Sylvester construction for the sharp d equals one case -/)
  (latexEnv := "lemma")]
lemma sharp_d_one_sylvester_source
    {psi C : ℝ}
    (hpsi : is_sharp_base 1 psi)
    (hC : 1 < C) :
    ∃ a : ℕ → ℕ,
      positive_nat_seq a ∧ StrictMono a ∧
      Filter.Tendsto (fun n : ℕ => normalized_by psi a n) Filter.atTop (𝓝 C) ∧
      rational_real (unweighted_series 1 a) := by
  classical
  have hd : 0 < 1 := by norm_num
  have hlast : last_weight_positive 1 (fun _ : Fin 1 => 1) :=
    (sharp_weights_are_one_fit_general (d := 1) (psi := psi) hd hpsi).2.1
  have hadm := sharp_d_one_floor_bounds_basic hpsi hC
  have hsum := sharp_d_one_floor_bounds_summable hpsi hC
  have hsep := sharp_d_one_floor_bounds_separated hpsi hC
  have hcond := sharp_d_one_floor_condition_diverges hpsi hC
  rcases negative_interval_construction (d := 1) (w := fun _ : Fin 1 => 1)
      (beta := sharp_lower_floor_bound psi C) (gamma := sharp_upper_floor_bound psi C)
      hd hlast hadm hsum hsep hcond with ⟨a, ha_pos, ha_bounds, hrat⟩
  exact sharp_d_one_strictify_interval_witness hpsi hC ha_pos ha_bounds hrat

@[blueprint "lem:sharp-d-one-sylvester-construction"
  (statement := /-- Let $\psi$ be the sharp base for $d=1$, and let $C>1$. There exists a
    strictly increasing positive integer sequence $a_n$ such that
    $a_n^{1/\psi^n}\to C$ and the reciprocal series
    $\sum_{n\ge0}1/a_n$ is rational. -/)
  (proof := /-- The upstream Sylvester--Engel source construction
    \cref{lem:sharp-d-one-sylvester-source} is stated with the same sharp-base and
    $C>1$ hypotheses. Its witness is a positive strictly increasing integer sequence with
    normalized limit $C$ and rational length-one reciprocal series, which is exactly the
    required conclusion. -/)
  (title := /-- Sylvester construction for the sharp d equals one case -/)
  (latexEnv := "lemma")]
lemma sharp_d_one_sylvester_construction
    {psi C : ℝ}
    (hpsi : is_sharp_base 1 psi)
    (hC : 1 < C) :
    ∃ a : ℕ → ℕ,
      positive_nat_seq a ∧ StrictMono a ∧
      Filter.Tendsto (fun n : ℕ => normalized_by psi a n) Filter.atTop (𝓝 C) ∧
      rational_real (unweighted_series 1 a) := by
  exact sharp_d_one_sylvester_source (psi := psi) (C := C) hpsi hC

@[blueprint "lem:sharp-rationality-d-one-sylvester"
  (statement := /-- Let $\psi$ and $C$ be real numbers. If $\psi$ is a sharp base for
    $d=1$ and $C>1$, then there exists a sequence $a:\mathbb N\to\mathbb N$ of
    positive integers which is strictly increasing, satisfies
    $a_n^{1/\psi^n}\to C$, and has rational reciprocal series
    $\sum_{n\ge0}1/a_n$. -/)
  (proof := /-- Apply \cref{lem:sharp-d-one-sylvester-construction} to the real numbers
    $\psi$ and $C$, using the hypotheses that $\psi$ is a sharp base for $d=1$ and that
    $C>1$. Its conclusion is exactly the required existential witness: a positive strictly
    increasing integer sequence with normalized limit $C$ and rational length-one reciprocal
    series. -/)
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
  exact sharp_d_one_sylvester_construction (psi := psi) (C := C) hpsi hC

@[blueprint "lem:sharp-rationality-d-ge-two-lower-bound-ge-two-pow-eventually"
  (statement := /-- Let $d\in\mathbb N$ and let $\psi,C\in\mathbb R$. If $\psi$ is a
    sharp base for $d$ and $1<C$, then for all sufficiently large $n$ one has
    $2^n\le\operatorname{sharp\_lower\_floor\_bound}(\psi,C,n)$. -/)
  (proof := /-- By \cref{def:is-sharp-base}, one has $\psi>1$. The standard exponential
    comparison gives $(\log_C2)n\le\psi^n$ for all sufficiently large $n$. Since $1<C$,
    monotonicity of $x\mapsto C^x$ gives $2^n\le C^{\psi^n}$. The additional exponent
    $n^2+1$ in \cref{def:sharp-lower-floor-bound} is non-negative, so
    $2^n\le C^{\psi^n+n^2+1}$; taking the natural floor gives the claimed eventual
    inequality. -/)
  (title := /-- Eventual geometric lower bound for sharp lower endpoints -/)
  (latexEnv := "lemma")]
lemma sharp_rationality_d_ge_two_lower_bound_ge_two_pow_eventually
    {d : ℕ} {psi C : ℝ}
    (hpsi : is_sharp_base d psi)
    (hC : 1 < C) :
    ∀ᶠ n in Filter.atTop, (2 : ℕ) ^ n ≤ sharp_lower_floor_bound psi C n := by
  have hpsi_gt : 1 < psi := hpsi.1
  have hpsi_pos : 0 < psi := zero_lt_one.trans hpsi_gt
  have hC_pos : 0 < C := zero_lt_one.trans hC
  have hC_ge : 1 ≤ C := le_of_lt hC
  have hsmall :=
    (isLittleO_coe_const_pow_of_one_lt (R := ℝ) hpsi_gt).const_mul_left (Real.logb C 2)
  have hevent := hsmall.eventuallyLE
  filter_upwards [hevent] with n hn
  have hpsi_pow_nonneg : 0 ≤ psi ^ n := pow_nonneg (le_of_lt hpsi_pos) n
  have hlog_le : Real.logb C 2 * (n : ℝ) ≤ psi ^ n := by
    have hn' : ‖Real.logb C 2 * (n : ℝ)‖ ≤ psi ^ n := by
      simpa [Real.norm_of_nonneg hpsi_pow_nonneg] using hn
    exact (Real.le_norm_self (Real.logb C 2 * (n : ℝ))).trans hn'
  have htwo_pow_eq : (2 : ℝ) ^ n = C ^ (Real.logb C 2 * (n : ℝ)) := by
    calc
      (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := by
        exact (Real.rpow_natCast (2 : ℝ) n).symm
      _ = (C ^ Real.logb C 2) ^ (n : ℝ) := by
        have hC_ne : C ≠ 1 := ne_of_gt hC
        have hlogb : C ^ Real.logb C (2 : ℝ) = (2 : ℝ) := by
          exact Real.rpow_logb (b := C) (b_pos := hC_pos) (b_ne_one := hC_ne)
            (by norm_num : 0 < (2 : ℝ))
        conv_lhs => rw [← hlogb]
      _ = C ^ (Real.logb C 2 * (n : ℝ)) := by
        rw [← Real.rpow_mul (le_of_lt hC_pos)]
  have htwo_le_cpsi : (2 : ℝ) ^ n ≤ C ^ (psi ^ n) := by
    rw [htwo_pow_eq]
    exact (Real.monotone_rpow_of_base_ge_one hC_ge) hlog_le
  have hexp_le : psi ^ n ≤ psi ^ n + (n : ℝ) ^ 2 + 1 := by
    nlinarith [sq_nonneg (n : ℝ)]
  have htwo_le_cfull : (2 : ℝ) ^ n ≤ C ^ (psi ^ n + (n : ℝ) ^ 2 + 1) :=
    htwo_le_cpsi.trans ((Real.monotone_rpow_of_base_ge_one hC_ge) hexp_le)
  dsimp [sharp_lower_floor_bound]
  have hcast : (((2 : ℕ) ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by
    norm_num
  exact Nat.le_floor (by simpa [hcast] using htwo_le_cfull)

@[blueprint "lem:sharp-rationality-d-ge-two-floor-bounds-successive-separated"
  (statement := /-- Let $d\in\mathbb N$ and let $\psi,C\in\mathbb R$. If $\psi$ is a
    sharp base for $d$ and $1<C$, then for all sufficiently large $n$ the upper sharp
    endpoint at $n$ is strictly below the lower sharp endpoint at $n+1$. -/)
  (proof := /-- By \cref{def:is-sharp-base}, one has $\psi>1$. The next lower exponent
    exceeds the current upper exponent by $\psi^n(\psi-1)+n+1$, which is at least $n$.
    Since $1<C$, eventually $C^n\ge2$, and hence eventually the extra factor between the
    two powers is at least $2$. The lower power is therefore at least the current upper
    power plus $1$. The standard floor estimates applied to
    \cref{def:sharp-lower-floor-bound, def:sharp-upper-floor-bound} give
    $\gamma_n<\beta_{n+1}$ eventually. -/)
  (title := /-- Eventual strict separation for sharp floor intervals -/)
  (latexEnv := "lemma")]
lemma sharp_rationality_d_ge_two_floor_bounds_successive_separated
    {d : ℕ} {psi C : ℝ}
    (hpsi : is_sharp_base d psi)
    (hC : 1 < C) :
    ∀ᶠ n in Filter.atTop,
      sharp_upper_floor_bound psi C n < sharp_lower_floor_bound psi C (n + 1) := by
  have hpsi_gt : 1 < psi := hpsi.1
  have hpsi_pos : 0 < psi := zero_lt_one.trans hpsi_gt
  have hpsi_sub_nonneg : 0 ≤ psi - 1 := by
    linarith
  have hC_pos : 0 < C := zero_lt_one.trans hC
  have hC_ge : 1 ≤ C := le_of_lt hC
  have hpow_large : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ C ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt hC).eventually_ge_atTop 2
  filter_upwards [hpow_large] with n hnCpow
  let upperExp : ℝ := psi ^ n + (n : ℝ) ^ 2 + (n : ℝ) + 1
  let nextExp : ℝ := psi ^ (n + 1) + ((n + 1 : ℕ) : ℝ) ^ 2 + 1
  let gap : ℝ := psi ^ n * (psi - 1) + (n : ℝ) + 1
  have hgap_ge_n : (n : ℝ) ≤ gap := by
    have hpow_nonneg : 0 ≤ psi ^ n := pow_nonneg (le_of_lt hpsi_pos) n
    have hmul_nonneg : 0 ≤ psi ^ n * (psi - 1) :=
      mul_nonneg hpow_nonneg hpsi_sub_nonneg
    dsimp [gap]
    nlinarith
  have hgap_large : (2 : ℝ) ≤ C ^ gap := by
    calc
      (2 : ℝ) ≤ C ^ n := hnCpow
      _ = C ^ (n : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ C ^ gap := (Real.monotone_rpow_of_base_ge_one hC_ge) hgap_ge_n
  have hupper_nonneg : 0 ≤ upperExp := by
    have hpow_nonneg : 0 ≤ psi ^ n := pow_nonneg (le_of_lt hpsi_pos) n
    have hsquare_nonneg : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
    have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp [upperExp]
    nlinarith
  have hupper_ge_one : 1 ≤ C ^ upperExp := Real.one_le_rpow hC_ge hupper_nonneg
  have hnext_eq : nextExp = upperExp + gap := by
    dsimp [nextExp, upperExp, gap]
    rw [pow_succ]
    push_cast
    ring_nf
  have hpow_next : C ^ nextExp = C ^ upperExp * C ^ gap := by
    rw [hnext_eq, Real.rpow_add hC_pos]
  have hupper_plus_one : C ^ upperExp + 1 ≤ C ^ nextExp := by
    rw [hpow_next]
    have htwice : C ^ upperExp + 1 ≤ C ^ upperExp * 2 := by
      nlinarith
    have hmul : C ^ upperExp * 2 ≤ C ^ upperExp * C ^ gap :=
      mul_le_mul_of_nonneg_left hgap_large (le_of_lt (Real.rpow_pos_of_pos hC_pos upperExp))
    exact htwice.trans hmul
  have hfloor_upper_le : (Nat.floor (C ^ upperExp) : ℝ) ≤ C ^ upperExp :=
    Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hC_pos upperExp))
  have hfloor_next_gt : C ^ nextExp - 1 < (Nat.floor (C ^ nextExp) : ℝ) :=
    Nat.sub_one_lt_floor (C ^ nextExp)
  have hcast_lt : (Nat.floor (C ^ upperExp) : ℝ) < (Nat.floor (C ^ nextExp) : ℝ) := by
    linarith
  have hnat_lt : Nat.floor (C ^ upperExp) < Nat.floor (C ^ nextExp) := by
    exact_mod_cast hcast_lt
  simpa [sharp_upper_floor_bound, sharp_lower_floor_bound, upperExp, nextExp] using hnat_lt

@[blueprint "lem:sharp-rationality-d-ge-two-strictify-interval-witness"
  (statement := /-- Let $d\in\mathbb N$ with $2\le d$, let $\psi$ be a sharp base for $d$,
    and let $1<C$. Suppose a positive sequence lies in the sharp floor intervals and has
    rational all-ones weighted series. Then after changing only finitely many initial terms
    one obtains a positive strictly increasing sequence with normalized limit $C$ and
    rational unweighted length-$d$ reciprocal series. -/)
  (proof := /-- The normalized limit for the original sequence follows from
    \cref{lem:sharp-floor-normalized-squeeze}. By
    \cref{lem:sharp-rationality-d-ge-two-lower-bound-ge-two-pow-eventually}, the lower
    endpoints eventually dominate $n$, and by
    \cref{lem:sharp-rationality-d-ge-two-floor-bounds-successive-separated}, the sharp floor
    intervals are eventually strictly ordered from one index to the next. Choose a common
    tail where both facts hold and replace the finite prefix by $1,2,\ldots,N$. The resulting
    sequence is positive and strictly increasing, agrees with the original sequence on the
    tail, and therefore has the same normalized limit. Its weighted rationality is preserved
    by \cref{lem:finite-prefix-modification-preserves-rationality}; finally
    \cref{lem:weighted-series-ones-eq-unweighted} identifies the all-ones weighted series
    with the unweighted length-$d$ reciprocal series. -/)
  (title := /-- Strictifying a sharp interval witness for d at least two -/)
  (latexEnv := "lemma")]
lemma sharp_rationality_d_ge_two_strictify_interval_witness
    {d : ℕ} {psi C : ℝ}
    (hd : 2 ≤ d)
    (hpsi : is_sharp_base d psi)
    (hC : 1 < C)
    {a : ℕ → ℕ}
    (ha_pos : positive_nat_seq a)
    (ha_bounds : ∀ n : ℕ,
      sharp_lower_floor_bound psi C n ≤ a n ∧ a n ≤ sharp_upper_floor_bound psi C n)
    (hrat : rational_real (weighted_series d (fun _ : Fin d => 1) a (fun _ : ℕ => 1))) :
    ∃ a' : ℕ → ℕ,
      positive_nat_seq a' ∧ StrictMono a' ∧
      Filter.Tendsto (fun n : ℕ => normalized_by psi a' n) Filter.atTop (𝓝 C) ∧
      rational_real (unweighted_series d a') := by
  classical
  have hlim_a := sharp_floor_normalized_squeeze hd hpsi hC a ha_bounds
  rcases Filter.eventually_atTop.1
      (sharp_rationality_d_ge_two_lower_bound_ge_two_pow_eventually hpsi hC) with
    ⟨Nlarge, hlarge0⟩
  rcases Filter.eventually_atTop.1
      (sharp_rationality_d_ge_two_floor_bounds_successive_separated hpsi hC) with
    ⟨Nsep, hsep0⟩
  let N : ℕ := max Nlarge Nsep
  have hlarge : ∀ n : ℕ, N ≤ n → n < sharp_lower_floor_bound psi C n := by
    intro n hn
    have htwo : (2 : ℕ) ^ n ≤ sharp_lower_floor_bound psi C n :=
      hlarge0 n ((Nat.le_max_left Nlarge Nsep).trans hn)
    exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self htwo
  have hsep : ∀ n : ℕ, N ≤ n → sharp_upper_floor_bound psi C n < sharp_lower_floor_bound psi C (n + 1) := by
    intro n hn
    exact hsep0 n ((Nat.le_max_right Nlarge Nsep).trans hn)
  let a' : ℕ → ℕ := fun n => if n < N then n + 1 else a n
  have htail : ∃ M : ℕ, ∀ n : ℕ, M ≤ n → a' n = a n := by
    refine ⟨N, ?_⟩
    intro n hn
    simp [a', not_lt_of_ge hn]
  have ha'_pos : positive_nat_seq a' := by
    intro n
    by_cases hn : n < N
    · simp [a', hn]
    · simpa [a', hn] using ha_pos n
  have ha'_mono : StrictMono a' := by
    apply strictMono_nat_of_lt_succ
    intro n
    by_cases hsucc : n + 1 < N
    · have hn : n < N := Nat.lt_trans (Nat.lt_succ_self n) hsucc
      simp [a', hn, hsucc]
    · by_cases hn : n < N
      · have hN_le_succ : N ≤ n + 1 := le_of_not_gt hsucc
        have hlarge_succ : n + 1 < a (n + 1) :=
          lt_of_lt_of_le (hlarge (n + 1) hN_le_succ) (ha_bounds (n + 1)).1
        simp [a', hn, hsucc]
        exact hlarge_succ
      · have hN_le_n : N ≤ n := le_of_not_gt hn
        have htail_n : a' n = a n := by simp [a', hn]
        have htail_succ : a' (n + 1) = a (n + 1) := by simp [a', hsucc]
        rw [htail_n, htail_succ]
        exact lt_of_le_of_lt (ha_bounds n).2 (lt_of_lt_of_le (hsep n hN_le_n) (ha_bounds (n + 1)).1)
  have hlim_a' : Filter.Tendsto (fun n : ℕ => normalized_by psi a' n) Filter.atTop (𝓝 C) := by
    have heq : (fun n : ℕ => normalized_by psi a n) =ᶠ[Filter.atTop]
        (fun n : ℕ => normalized_by psi a' n) := by
      refine Filter.eventually_atTop.2 ⟨N, ?_⟩
      intro n hn
      simp [normalized_by, a', not_lt_of_ge hn]
    exact hlim_a.congr' heq
  have hrat_weighted' : rational_real (weighted_series d (fun _ : Fin d => 1) a' (fun _ : ℕ => 1)) :=
    finite_prefix_modification_preserves_rationality (d := d) (w := fun _ : Fin d => 1)
      ha_pos ha'_pos htail hrat
  have hrat_unweighted : rational_real (unweighted_series d a') := by
    simpa [weighted_series_ones_eq_unweighted] using hrat_weighted'
  exact ⟨a', ha'_pos, ha'_mono, hlim_a', hrat_unweighted⟩

@[blueprint "lem:sharp-rationality-d-ge-two-construction"
  (statement := /-- Let $d\in\mathbb N$ and let $\psi,C\in\mathbb R$. Assume that
    $2\le d$, that $\psi$ is a sharp base for $d$, and that $1<C$. Then there exists a
    sequence $a:\mathbb N\to\mathbb N$ of positive integers such that $a$ is strictly
    increasing, $\operatorname{normalized\_by}(\psi,a,n)$ tends to $C$ as $n\to\infty$,
    and $\operatorname{unweighted\_series}(d,a)$ is rational. -/)
  (proof := /-- Invoke \cref{lem:negative-floor-sequences-for-sharp} for the packaged sharp
    floor-sequence data. Then take the explicit sharp lower and upper floor bounds. Their
    admissibility, summability, separation, and negative-condition hypotheses are supplied by
    \cref{lem:sharp-floor-bounds-basic, lem:sharp-floor-bounds-summable,
    lem:sharp-floor-bounds-separated, lem:sharp-floor-condition-diverges}. Applying
    \cref{lem:negative-interval-construction} gives a positive sequence in these intervals
    whose all-ones weighted series is rational. The local strictification lemma
    \cref{lem:sharp-rationality-d-ge-two-strictify-interval-witness} changes only a finite
    prefix and returns a positive strictly increasing sequence with normalized limit $C$ and
    rational unweighted length-$d$ reciprocal series. -/)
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
  classical
  rcases (negative_floor_sequences_for_sharp (d := d) (psi := psi) (C := C) hd hpsi hC) with
    ⟨_, _, _, _, _, _, _⟩
  have hd_pos : 0 < d := lt_of_lt_of_le (by norm_num : 0 < 2) hd
  have hlast : last_weight_positive d (fun _ : Fin d => 1) := by
    intro j hj
    simp
  have hadm := sharp_floor_bounds_basic hd hpsi hC
  have hsum := sharp_floor_bounds_summable hd hpsi hC
  have hsep := sharp_floor_bounds_separated hd hpsi hC
  have hcond := sharp_floor_condition_diverges hd hpsi hC
  rcases negative_interval_construction (d := d) (w := fun _ : Fin d => 1)
      (beta := sharp_lower_floor_bound psi C) (gamma := sharp_upper_floor_bound psi C)
      hd_pos hlast hadm hsum hsep hcond with ⟨a, ha_pos, ha_bounds, hrat⟩
  exact sharp_rationality_d_ge_two_strictify_interval_witness
    (d := d) (psi := psi) (C := C) hd hpsi hC ha_pos ha_bounds hrat

@[blueprint "thm:erdos1051-sharp-rationality"
  (statement := /-- Let $d$ be a positive integer, and let $\psi$ be a real number greater
    than $1$ such that $\psi^d=\psi^{d-1}+1$ and every real number $\theta>1$ satisfying
    $\theta^d=\theta^{d-1}+1$ is equal to $\psi$. For every real number $C>1$, there exists
    a strictly increasing sequence $a:\mathbb N\to\mathbb N$ of positive integers such that
    $a_n^{1/\psi^n}\to C$ and the zero-indexed reciprocal series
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
  by_cases hd1 : d = 1
  · subst d
    exact sharp_rationality_d_one_sylvester (psi := psi) (C := C) hpsi hC
  · have hd2 : 2 ≤ d := by omega
    exact sharp_rationality_d_ge_two_construction (d := d) (psi := psi) (C := C) hd2 hpsi hC

@[blueprint "lem:golden-sharp-base"
  (statement := /-- There exists a real number $\psi$ that is a sharp base for $d=2$. -/)
  (proof := /-- By \cref{def:is-sharp-base}, it suffices to exhibit a real number greater
    than $1$ which satisfies $\psi^2=\psi+1$ and is the unique solution above $1$ of that
    equation. The witness $(1+\sqrt5)/2$ has these properties: its defining equation follows
    from $(\sqrt5)^2=5$, and any solution $\theta>1$ satisfies
    $(2\theta-1)^2=5$ with $2\theta-1\ge0$, hence $2\theta-1=\sqrt5$ and
    $\theta=(1+\sqrt5)/2$. -/)
  (title := /-- The d=2 sharp base -/)
  (latexEnv := "lemma")]
lemma golden_sharp_base :
    ∃ psi : ℝ, is_sharp_base 2 psi := by
  refine ⟨(1 + Real.sqrt (5 : ℝ)) / 2, ?_⟩
  unfold is_sharp_base
  constructor
  · have hsqrt_gt_one : 1 < Real.sqrt (5 : ℝ) := by
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    nlinarith
  constructor
  · have hsqrt_sq : Real.sqrt (5 : ℝ) ^ 2 = (5 : ℝ) :=
      Real.sq_sqrt (by norm_num)
    nlinarith
  · intro theta htheta heq
    have hquad : theta ^ 2 = theta + 1 := by
      simpa using heq
    have hsq5 : (2 * theta - 1) ^ 2 = (5 : ℝ) := by
      nlinarith
    have hnonneg : 0 ≤ 2 * theta - 1 := by
      nlinarith
    have hsqrt_eq : Real.sqrt (5 : ℝ) = 2 * theta - 1 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) hnonneg]
      exact hsq5.symm
    nlinarith

@[blueprint "lem:original-liminf-implies-sharp-growth"
  (statement := /-- Let $a : \mathbb N\to\mathbb N$ be a sequence of positive integers, and
    let $\psi$ be the sharp base for $d=2$. If $\liminf_n a_n^{1/2^n}>1$, then
    $a_n^{1/\psi^n}\to\infty$. -/)
  (proof := /-- By \cref{def:is-sharp-base}, $1<\psi$ and $\psi^2=\psi+1$, hence
    $\psi<2$ and $q=2/\psi>1$. Let $x_n=a_n^{1/2^n}$ and
    $L=\liminf_n x_n$. Choose $c=(1+L)/2$; the hypothesis gives $1<c<L$, and the
    defining lower-bound property of the liminf gives $c<x_n$ eventually. Since $q>1$, the
    sequence $q^n$ tends to infinity, and since $c>1$, the sequence $c^{q^n}$ tends to
    infinity. By \cref{def:normalized-by}, for every $n$ one has
    $a_n^{1/\psi^n}=(a_n^{1/2^n})^{q^n}$. By \cref{def:positive-nat-seq}, $0<a_n$ for
    every $n$, so for all sufficiently large $n$ monotonicity of real powers with
    non-negative exponent gives $c^{q^n}\le (a_n^{1/2^n})^{q^n}$. Thus
    $a_n^{1/\psi^n}$ is eventually above every real bound. -/)
  (title := /-- Base change from two to the golden ratio -/)
  (latexEnv := "lemma")]
lemma original_liminf_implies_sharp_growth
    {psi : ℝ} {a : ℕ → ℕ}
    (hpsi : is_sharp_base 2 psi)
    (ha_pos : positive_nat_seq a)
    (hliminf :
      1 < Filter.liminf (fun n : ℕ => normalized_by (2 : ℝ) a n) Filter.atTop) :
    Filter.Tendsto (fun n : ℕ => normalized_by psi a n) Filter.atTop Filter.atTop := by
  have hpsi_gt_one : 1 < psi := hpsi.1
  have hpsi_pos : 0 < psi := lt_trans zero_lt_one hpsi_gt_one
  have hpsi_eq : psi ^ 2 = psi + 1 := by
    simpa using hpsi.2.1
  have hpsi_lt_two : psi < 2 := by
    by_contra hnot
    have hge : 2 ≤ psi := le_of_not_gt hnot
    nlinarith
  have hq : 1 < (2 : ℝ) / psi := by
    calc
      (1 : ℝ) = psi * psi⁻¹ := by
        rw [mul_inv_cancel₀ hpsi_pos.ne']
      _ < 2 * psi⁻¹ := by
        exact mul_lt_mul_of_pos_right hpsi_lt_two (inv_pos.mpr hpsi_pos)
      _ = 2 / psi := by
        rw [div_eq_mul_inv]
  let x : ℕ → ℝ := fun n => normalized_by (2 : ℝ) a n
  let L : ℝ := Filter.liminf x Filter.atTop
  let c : ℝ := (1 + L) / 2
  have hliminf' : 1 < L := by
    simpa [L, x] using hliminf
  have hc_gt_one : 1 < c := by
    dsimp [c]
    linarith
  have hc_pos : 0 < c := lt_trans zero_lt_one hc_gt_one
  have hc_lt_L : c < L := by
    dsimp [c]
    linarith
  have hx_bdd :
      Filter.atTop.IsBoundedUnder (· ≥ ·) x := by
    refine Filter.isBoundedUnder_of ?_
    refine ⟨0, ?_⟩
    intro n
    dsimp [x, normalized_by]
    have ha_pos_real : 0 < (a n : ℝ) := by
      exact_mod_cast ha_pos n
    exact Real.rpow_nonneg (le_of_lt ha_pos_real) _
  have hx_eventually : ∀ᶠ n in Filter.atTop, c < x n := by
    exact Filter.eventually_lt_of_lt_liminf hc_lt_L hx_bdd
  have htend_c : Filter.Tendsto (fun y : ℝ => c ^ y) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    have htend_nat : Filter.Tendsto (fun n : ℕ => c ^ n) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hc_gt_one
    obtain ⟨m, hm⟩ := Filter.tendsto_atTop_atTop.mp htend_nat B
    refine ⟨(m : ℝ), ?_⟩
    intro y hy
    calc
      B ≤ c ^ m := hm m le_rfl
      _ = c ^ (m : ℝ) := by
        rw [Real.rpow_natCast]
      _ ≤ c ^ y := (Real.rpow_le_rpow_left_iff hc_gt_one).2 hy
  have hq_tend :
      Filter.Tendsto (fun n : ℕ => ((2 : ℝ) / psi) ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hq
  have hcq_tend :
      Filter.Tendsto (fun n : ℕ => c ^ (((2 : ℝ) / psi) ^ n)) Filter.atTop Filter.atTop :=
    htend_c.comp hq_tend
  have hpow_eq :
      ∀ n : ℕ,
        normalized_by psi a n = x n ^ (((2 : ℝ) / psi) ^ n) := by
    intro n
    have ha_nonneg : 0 ≤ (a n : ℝ) := by
      have ha_pos_real : 0 < (a n : ℝ) := by
        exact_mod_cast ha_pos n
      exact le_of_lt ha_pos_real
    have htwo_ne : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    have hpsi_ne : psi ^ n ≠ 0 := pow_ne_zero n hpsi_pos.ne'
    have hexp : (((2 : ℝ) ^ n)⁻¹) * (((2 : ℝ) / psi) ^ n) = (psi ^ n)⁻¹ := by
      rw [div_pow]
      field_simp [htwo_ne, hpsi_ne]
    calc
      normalized_by psi a n = (a n : ℝ) ^ ((psi ^ n)⁻¹ : ℝ) := rfl
      _ = (a n : ℝ) ^ ((((2 : ℝ) ^ n)⁻¹) * (((2 : ℝ) / psi) ^ n)) := by
        rw [hexp]
      _ = ((a n : ℝ) ^ (((2 : ℝ) ^ n)⁻¹ : ℝ)) ^ (((2 : ℝ) / psi) ^ n) := by
        exact Real.rpow_mul ha_nonneg _ _
      _ = x n ^ (((2 : ℝ) / psi) ^ n) := rfl
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hB_eventually : ∀ᶠ n in Filter.atTop, B ≤ c ^ (((2 : ℝ) / psi) ^ n) :=
    hcq_tend.eventually_ge_atTop B
  have htarget_eventually :
      ∀ᶠ n in Filter.atTop, B ≤ normalized_by psi a n := by
    filter_upwards [hB_eventually, hx_eventually] with n hB hx_lower
    have hqn_nonneg : 0 ≤ (((2 : ℝ) / psi) ^ n) :=
      pow_nonneg (le_of_lt (lt_trans zero_lt_one hq)) n
    calc
      B ≤ c ^ (((2 : ℝ) / psi) ^ n) := hB
      _ ≤ x n ^ (((2 : ℝ) / psi) ^ n) :=
        Real.rpow_le_rpow (le_of_lt hc_pos) (le_of_lt hx_lower) hqn_nonneg
      _ = normalized_by psi a n := (hpow_eq n).symm
  exact Filter.eventually_atTop.mp htarget_eventually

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
  rcases golden_sharp_base with ⟨psi, hpsi⟩
  exact erdos1051_sharp_irrationality (d := 2) (psi := psi) (a := a) (by norm_num)
    hpsi ha_pos ha_strict.monotone
    (original_liminf_implies_sharp_growth (psi := psi) (a := a) hpsi ha_pos hliminf)
