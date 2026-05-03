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
  (statement := /-- Let $d\ge1$, let $w_0,\ldots,w_{d-1}$ be non-negative weights with
    positive last weight, let $W$ be their maximum, and let $c$ be the unique positive root
    of the associated weight polynomial. Suppose that $a_n$ and $b_n$ are positive integer
    sequences, that $a_n$ is non-decreasing, that the stated polynomial numerator and
    denominator bounds hold for some $0<\eta<\tau$, and that $a_n^{1/c^n}$ is unbounded.
    Then the normalized weighted tails are arbitrarily small along arbitrarily large
    indices: for every $\epsilon>0$ and every threshold $N_0$, some $N\ge N_0$ satisfies
    $D_N\sum_{n>N}b_n/(a_n^{w_0}\cdots a_{n+d-1}^{w_{d-1}})<\epsilon$. -/)
  (proof := /-- The proof is the three-case argument of the source. The infinitely many peak
    indices are supplied by \cref{lem:borel-peak-set-infinite}. Case A uses
    \cref{lem:weighted-tail-bound-polynomial}; Case B uses
    \cref{lem:weighted-tail-bound-exponential} together with
    \cref{lem:weighted-local-peak}; Case C combines both tail estimates with the local peak
    inequality after selecting the first relevant local peak inside a long interval. In each
    case one obtains, beyond any prescribed threshold, an index at which the normalized tail
    is smaller than the prescribed positive $\epsilon$. -/)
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
        (denominator_product W a N : ℝ) * weighted_tail d w a b N < epsilon := by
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
    \cref{lem:mahler-criterion} would give a positive constant $\epsilon$ and an eventual
    lower bound by $\epsilon$ for the normalized tails. The frequently-small conclusion of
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
  sorry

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
