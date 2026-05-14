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
    $D_m=\operatorname{denominator\_product}(W,a,m)$. Then there exist
    $C_{\rm poly}>0$ and $\theta>0$ such that
    $\operatorname{weighted\_tail}(d,w,a,b,N)\le C_{\rm poly}/A_{N+1}^{\theta}$ for every
    $N$, and the following implication holds.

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
    $C_{\rm poly}/A_{N+1}^{\theta}$. Fix $\eta\ge 0$, $C_{\rm exp}>0$, and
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
    :
    ∃ Cpoly theta : ℝ, 0 < Cpoly ∧ 0 < theta ∧
      (∀ N : ℕ,
        weighted_tail d w a b N ≤
          Cpoly / (weighted_window d w a (N + 1)) ^ theta) ∧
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
  refine ⟨Cpoly, theta, hCpoly, htheta, htail_bound, ?_⟩
  intro eta Cexp heta hCexp hb_eta epsilon hepsilon hnot_exp hmixed_small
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
    $D_{N+d-1}(C/A_{N+1}^{\theta})<\epsilon$. Then there exist
    $C_{\rm poly},\theta>0$ such that
    $\operatorname{weighted\_tail}(d,w,a,b,N)\le C_{\rm poly}/A_{N+1}^{\theta}$ for every
    $N$, and such that the following assertion holds. For every $\eta\ge0$, every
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
    hypothesis, and the negated polynomial case-production alternative. It supplies positive
    constants $C_{\rm poly}$ and $\theta$, the polynomial tail majorant for these same
    constants, and, for every admissible numerator exponent, positive logarithmic-tail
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
    :
    ∃ Cpoly theta : ℝ, 0 < Cpoly ∧ 0 < theta ∧
      (∀ N : ℕ,
        weighted_tail d w a b N ≤
          Cpoly / (weighted_window d w a (N + 1)) ^ theta) ∧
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
      hd hW hlast hc ha_pos hb_pos ha_mono hpoly hgrowth hnot_poly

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
    $c\in\mathbb R$. Assume $0<d$, that $W$ is the maximum of the weights $w$, that the
    last weight is positive, and that $c$ is the unique positive root of
    $\operatorname{weight\_polynomial}(d,w,W)$. Assume that $a$ and $b$ are positive
    natural-valued sequences, that $a$ is monotone, that $a$ is normalized-unbounded with
    respect to $c$, and that there are real numbers $\eta_0,\tau$ with
    $0<\eta_0<\tau$ such that $b_n\le(n+1)^{\eta_0}$ and
    $(n+1)^{1+\tau}\le A_n$ for every $n$, where
    $A_n=\operatorname{weighted\_window}(d,w,a,n)$. Suppose the polynomial
    frequent-at-top alternative fails, namely it is not the case that for every positive
    $C$ and $\theta$ and every positive $\epsilon$ the inequality
    $D_{N+d-1}(C/A_{N+1}^{\theta})<\epsilon$ holds for arbitrarily large $N$, where
    $D_m=\operatorname{denominator\_product}(W,a,m)$. Fix positive constants
    $C_{\rm poly}$ and $\theta$ such that
    $\operatorname{weighted\_tail}(d,w,a,b,N)\le C_{\rm poly}/A_{N+1}^{\theta}$ for
    every $N$.

    Then, for every real $\eta$ and $C_{\rm exp}$ with $0\le\eta$ and
    $0<C_{\rm exp}$, if $b_n\le(n+1)^\eta$ for every $n$, then for every
    $\epsilon>0$ the following implication holds. Assume that
    $D_{N+d-1}(C_{\rm poly}/A_{N+1}^{\theta})<\epsilon/3$ for arbitrarily large $N$, and
    that the two inequalities
    \[
      D_{N+d-1}(C_{\rm poly}/A_{N+1}^{\theta})<\epsilon/3,
      \qquad
      D_{N+d-1}\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}<\epsilon/3
    \]
    hold simultaneously for arbitrarily large $N$. If it is not true that, for
    arbitrarily large $N$, one has both $\exp(n+1)\le A_n$ for every $n\ge N+1$ and
    $D_{N+d-1}C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1}<\epsilon$, then there are
    arbitrarily large $N$ for which there exist $P,Q\in\mathbb N$ satisfying
    $N+1\le P$, $P+d-1\le Q$, the logarithmic peak inequality
    \[
      \frac{\log a_k}{c^k}
      < \frac{\log a_{Q+1}/c^{Q+1}}{1+(Q+1)^{-2}}
      \qquad(P\le k\le Q),
    \]
    and the three estimates
    \[
      D_{N+d-1}(C_{\rm poly}/A_{N+1}^{\theta})<\epsilon/3,
      \quad
      D_{N+d-1}\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}<\epsilon/3,
    \]
    and
    $D_{N+d-1}a_{Q+1}^{-((Q+1)^2+1)^{-1}}<\epsilon/3$. -/)
  (proof := /-- Apply \cref{lem:weighted-tail-transition-input-production} with the
    given data $d,W,w,a,b,c$, the structural hypotheses on the weights and the root $c$,
    the positivity and monotonicity hypotheses for $a$ and $b$, the polynomial growth
    hypothesis, the normalized-unboundedness hypothesis, the negation of the polynomial
    frequent-at-top alternative, the positive constants $C_{\rm poly}$ and $\theta$, and
    the pointwise polynomial tail majorant. The conclusion of that lemma is exactly the
    remaining quantified assertion: for every real $\eta$ with $0\le\eta$, every
    $C_{\rm exp}>0$, every pointwise bound $b_n\le(n+1)^\eta$, and every
    $\epsilon>0$, the two stated frequent-at-top smallness hypotheses and the failure of
    the matching exponential frequent-at-top assertion yield arbitrarily large
    transition ranges $N,P,Q$ satisfying the logarithmic peak inequality and the three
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
  exact weighted_tail_transition_input_production hd hW hlast hc ha_pos hb_pos ha_mono
    hpoly hgrowth hnot_poly Cpoly theta hCpoly htheta htail_bound

@[blueprint "lem:weighted-tail-exponential-alternative-from-frequent-lower-growth"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Put $A_n=\operatorname{weighted\_window}(d,w,a,n)$ and
    $D_m=\operatorname{denominator\_product}(W,a,m)$. Assume $0<d$, that $W$ is the
    maximum of the weights, that $c$ is the unique positive root of the associated
    weight polynomial, that $a$ is a positive integer sequence, and that
    $a_n^{1/c^n}$ is unbounded above. Let $\eta\ge0$, let $C_{\rm exp}>0$, and let
    $\epsilon>0$. If the exponential lower-growth premise
    $\exp(n+1)\le A_n$ for all $n\ge N+1$ holds for arbitrarily large $N$, then the
    matching exponential alternative is frequent at $\operatorname{atTop}$: for
    arbitrarily large $N$, the same lower-growth premise holds and
    \[
      D_{N+d-1}\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}<\epsilon.
    \] -/)
  (proof := /-- Fix an arbitrary lower bound. By
    \cref{lem:weighted-local-peak-base-gt-one} one has $1<c$, and by
    \cref{lem:weighted-local-peak-weight-positive} one has $0<W$. Choose an integer
    $m\ge 1+\eta$. The standard polynomial-over-exponential limit for the base $c>1$
    gives a threshold after which the kernel
    $K(c^{Q+1}/((Q+1)^2+1))^m\exp(-c^{Q+1}/(2((Q+1)^2+1)))$ is smaller than
    $\epsilon$, and after which $((Q+1)^2+1)$ is at most the same exponential kernel
    variable. Choose an index where $a_n^{1/c^n}>e$, and then use
    \cref{lem:normalized-borel-peak-to-log-peak} beyond all these thresholds to obtain
    a peak $Q$. Put $N'=Q+1-d$. The lower-growth hypothesis is inherited from the
    original lower-growth index because $N'$ lies farther out in the tail. The identity
    \cref{lem:denominator-product-local-window}, together with
    \cref{lem:weighted-local-peak} applied with $P=0$, bounds
    $D_{N'+d-1}/A_{N'+1}$ by
    $a_{Q+1}^{-((Q+1)^2+1)^{-1}}$. The peak inequality at the preliminary large index
    gives $c^{Q+1}<\log a_{Q+1}$; the peak inequalities over the shifted window then give
    $\log A_{N'+1}\le dW\log a_{Q+1}$. Combining this logarithmic bound with the kernel
    estimate proves the displayed exponential smallness at $N'$. Since the original lower
    bound was arbitrary, these $N'$ occur frequently at $\operatorname{atTop}$. -/)
  (title := /-- Frequent lower growth forces the exponential alternative -/)
  (latexEnv := "lemma")]
lemma weighted_tail_exponential_alternative_from_frequent_lower_growth
    {d W : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ} {c : ℝ}
    (hd : 0 < d)
    (hW : is_weight_maximum d w W)
    (hc : unique_positive_root (weight_polynomial d w W) c)
    (ha_pos : positive_nat_seq a)
    (hgrowth : normalized_unbounded c a)
    {eta Cexp epsilon : ℝ}
    (heta : 0 ≤ eta)
    (hCexp : 0 < Cexp)
    (hepsilon : 0 < epsilon)
    (hlower_freq : ∃ᶠ N : ℕ in Filter.atTop,
      ∀ n : ℕ, N + 1 ≤ n →
        Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) :
    ∃ᶠ N : ℕ in Filter.atTop,
      (∀ n : ℕ, N + 1 ≤ n →
        Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) ∧
      (denominator_product W a (N + d - 1) : ℝ) *
          (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
            weighted_window d w a (N + 1)) < epsilon := by
  classical
  rw [Filter.frequently_atTop] at hlower_freq ⊢
  intro M
  rcases hlower_freq M with ⟨N0, hMN0, hlower0⟩
  have hc_gt_one : 1 < c :=
    weighted_local_peak_base_gt_one (d := d) (W := W) (w := w) (c := c) hW hc
  have hc_pos : 0 < c := lt_trans zero_lt_one hc_gt_one
  obtain ⟨m, hm_eta⟩ := exists_nat_ge (1 + eta : ℝ)
  have hm_nonneg : 0 ≤ (m : ℝ) := by positivity
  have hy0_atTop :
      Filter.Tendsto
        (fun Q : ℕ =>
          c ^ (Q + 1) /
            (((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)))
        Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    by_cases hBpos : 0 < B
    · have hsmall :
          ∀ᶠ n : ℕ in Filter.atTop, (((n : ℝ) ^ (6 : ℕ)) / c ^ n : ℝ) ≤ 1 / B := by
        have ht := tendsto_pow_const_div_const_pow_of_one_lt 6 hc_gt_one
        exact ht.eventually (Iic_mem_nhds (one_div_pos.mpr hBpos))
      rcases Filter.eventually_atTop.1 hsmall with ⟨R, hR⟩
      refine Filter.eventually_atTop.2 ⟨max R 1, ?_⟩
      intro Q hQ
      have hR_le : R ≤ Q + 1 := by omega
      have hratio := hR (Q + 1) hR_le
      have hQp1_ge_two_nat : 2 ≤ Q + 1 := by omega
      have hQp1_ge_two : (2 : ℝ) ≤ ((Q + 1 : ℕ) : ℝ) := by exact_mod_cast hQp1_ge_two_nat
      have hden_pos : 0 < ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1) := by positivity
      have hcpow_pos : 0 < c ^ (Q + 1) := pow_pos hc_pos (Q + 1)
      have hden_le_cube :
          ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1) ≤
            (((Q + 1 : ℕ) : ℝ) ^ (3 : ℕ)) := by
        nlinarith [hQp1_ge_two]
      have hden_sq_le_six :
          ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1) ^ (2 : ℕ) ≤
            (((Q + 1 : ℕ) : ℝ) ^ (6 : ℕ)) := by
        nlinarith [hden_le_cube, hden_pos]
      have hB_mul_six_le : B * (((Q + 1 : ℕ) : ℝ) ^ (6 : ℕ)) ≤ c ^ (Q + 1) := by
        have hmul := (mul_le_mul_of_nonneg_left hratio hBpos.le)
        field_simp [hBpos.ne'] at hmul
        simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
      have hB_mul_den_sq_le :
          B * (((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1) ^ (2 : ℕ)) ≤ c ^ (Q + 1) := by
        exact (mul_le_mul_of_nonneg_left hden_sq_le_six hBpos.le).trans hB_mul_six_le
      have hB_mul_den_le :
          B * (((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)) ≤ c ^ (Q + 1) := by
        have hden_ge_one : (1 : ℝ) ≤ ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1) := by
          have hsq_nonneg : 0 ≤ (((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) := by positivity
          linarith
        have hden_le_den_sq :
            ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1) ≤
              (((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1) ^ (2 : ℕ)) := by
          nlinarith [hden_ge_one]
        exact (mul_le_mul_of_nonneg_left hden_le_den_sq hBpos.le).trans hB_mul_den_sq_le
      exact (le_div_iff₀ hden_pos).2 hB_mul_den_le
    · refine Filter.Eventually.of_forall ?_
      intro Q
      have hden_pos : 0 < ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1) := by positivity
      have hy_nonneg : 0 ≤ c ^ (Q + 1) /
          (((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)) := by positivity
      exact le_trans (le_of_not_gt hBpos) hy_nonneg
  let kernel : ℕ → ℝ := fun Q : ℕ =>
    c ^ (Q + 1) / (((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1))
  let Kkernel : ℝ :=
    Cexp * (((d : ℝ) * (W : ℝ)) ^ (m : ℝ)) * (((2 : ℝ) * (m : ℝ)) ^ (m : ℝ))
  have hkernel_tendsto :
      Filter.Tendsto (fun Q : ℕ => Kkernel * (kernel Q) ^ (m : ℝ) *
        Real.exp (-(1 / 2 : ℝ) * kernel Q)) Filter.atTop (𝓝 0) := by
    have hcore : Filter.Tendsto (fun Q : ℕ => (kernel Q) ^ (m : ℝ) *
        Real.exp (-(1 / 2 : ℝ) * kernel Q)) Filter.atTop (𝓝 0) := by
      have hbase : Filter.Tendsto kernel Filter.atTop Filter.atTop := by
        simpa [kernel] using hy0_atTop
      exact (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s := (m : ℝ))
        (b := (1 / 2 : ℝ)) (by norm_num)).comp hbase
    simpa [mul_assoc] using hcore.const_mul Kkernel
  have hkernel_eventually :
      ∀ᶠ Q : ℕ in Filter.atTop,
        Kkernel * (kernel Q) ^ (m : ℝ) * Real.exp (-(1 / 2 : ℝ) * kernel Q) < epsilon := by
    exact hkernel_tendsto.eventually (Iio_mem_nhds hepsilon)
  rcases Filter.eventually_atTop.1 hkernel_eventually with ⟨Rkernel, hRkernel⟩
  have hden_le_kernel_eventually :
      ∀ᶠ Q : ℕ in Filter.atTop,
        (((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)) ≤ kernel Q := by
    have hsmall :
        ∀ᶠ n : ℕ in Filter.atTop, (((n : ℝ) ^ (6 : ℕ)) / c ^ n : ℝ) ≤ 1 := by
      have ht := tendsto_pow_const_div_const_pow_of_one_lt 6 hc_gt_one
      exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
    rcases Filter.eventually_atTop.1 hsmall with ⟨R, hR⟩
    refine Filter.eventually_atTop.2 ⟨max R 1, ?_⟩
    intro Q hQ
    have hR_le : R ≤ Q + 1 := by omega
    have hratio := hR (Q + 1) hR_le
    have hQp1_ge_two_nat : 2 ≤ Q + 1 := by omega
    have hQp1_ge_two : (2 : ℝ) ≤ ((Q + 1 : ℕ) : ℝ) := by exact_mod_cast hQp1_ge_two_nat
    have hden_pos : 0 < ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1) := by positivity
    have hcpow_pos : 0 < c ^ (Q + 1) := pow_pos hc_pos (Q + 1)
    have hden_le_cube :
        ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1) ≤
          (((Q + 1 : ℕ) : ℝ) ^ (3 : ℕ)) := by
      nlinarith [hQp1_ge_two]
    have hden_sq_le_six :
        ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1) ^ (2 : ℕ) ≤
          (((Q + 1 : ℕ) : ℝ) ^ (6 : ℕ)) := by
      nlinarith [hden_le_cube, hden_pos]
    have hsix_le_cpow : (((Q + 1 : ℕ) : ℝ) ^ (6 : ℕ)) ≤ c ^ (Q + 1) := by
      have hmul := hratio
      field_simp [hcpow_pos.ne'] at hmul
      simpa using hmul
    have hden_sq_le_cpow :
        ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1) ^ (2 : ℕ) ≤ c ^ (Q + 1) :=
      hden_sq_le_six.trans hsix_le_cpow
    have hden_mul_le :
        ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1) *
          ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1) ≤ c ^ (Q + 1) := by
      simpa [pow_two] using hden_sq_le_cpow
    have hle_div : ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1) ≤
        c ^ (Q + 1) / (((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)) := by
      exact (le_div_iff₀ hden_pos).2 hden_mul_le
    simpa [kernel] using hle_div
  rcases Filter.eventually_atTop.1 hden_le_kernel_eventually with ⟨Rden, hRden⟩
  obtain ⟨nBig, hnBig⟩ := hgrowth (Real.exp 1)
  have hlog_nBig : 1 < Real.log (a nBig : ℝ) / c ^ nBig := by
    have ha_n_pos : 0 < (a nBig : ℝ) := by exact_mod_cast ha_pos nBig
    have hnorm_pos : 0 < normalized_by c a nBig := by
      dsimp [normalized_by]
      exact Real.rpow_pos_of_pos ha_n_pos _
    have hlog_norm : Real.log (normalized_by c a nBig) = Real.log (a nBig : ℝ) / c ^ nBig := by
      dsimp [normalized_by]
      rw [Real.log_rpow ha_n_pos]
      simp [div_eq_mul_inv, mul_comm]
    have hlog_gt : Real.log (Real.exp 1) < Real.log (normalized_by c a nBig) :=
      (Real.log_lt_log_iff (Real.exp_pos 1) hnorm_pos).2 hnBig
    rw [Real.log_exp] at hlog_gt
    simpa [hlog_norm] using hlog_gt
  have hpeaks :=
    normalized_borel_peak_to_log_peak (d := d) (W := W) (w := w) (a := a) (c := c)
      hW hc ha_pos hgrowth
  rw [Filter.frequently_atTop] at hpeaks
  obtain ⟨Q, hQge, hpeakQ⟩ := hpeaks (max (max (max (N0 + d) Rkernel) Rden) nBig)
  let N : ℕ := Q + 1 - d
  have hN_ge_M : N ≥ M := by
    dsimp [N]
    omega
  have hlowerN : ∀ n : ℕ, N + 1 ≤ n →
      Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n := by
    intro n hn
    exact hlower0 n (by
      dsimp [N] at hn
      omega)
  have hQ_window : 0 + d - 1 ≤ Q := by
    omega
  have hpeak_interval : ∀ k : ℕ, 0 ≤ k → k ≤ Q →
      Real.log (a k : ℝ) / c ^ k <
        (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
          (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹)) := by
    intro k _ hkQ
    exact hpeakQ k hkQ
  have hlocal :=
    weighted_local_peak (d := d) (W := W) (w := w) (a := a) (c := c)
      (P := 0) (Q := Q) hd hW hc hQ_window hpeak_interval
  have hNd : N + d - 1 = Q := by
    dsimp [N]
    omega
  have hN1 : N + 1 = Q + 1 - (d - 1) := by
    dsimp [N]
    omega
  have hquot_le :
      (denominator_product W a (N + d - 1) : ℝ) /
          weighted_window d w a (N + 1) ≤
        (a (Q + 1) : ℝ) ^ (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹)) := by
    calc
      (denominator_product W a (N + d - 1) : ℝ) /
          weighted_window d w a (N + 1) =
          ((∏ k ∈ Finset.Icc 0 Q, (a k : ℝ)) ^ W) /
            weighted_window d w a (Q + 1 - (d - 1)) := by
        simpa [hNd, hN1] using
          denominator_product_local_window (d := d) (W := W) (w := w) (a := a) hd N
      _ ≤ (a (Q + 1) : ℝ) ^ (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹)) := hlocal
  have hA_pos : 0 < weighted_window d w a (N + 1) := by
    unfold weighted_window
    exact Finset.prod_pos (fun j _ => by
      exact pow_pos (by exact_mod_cast ha_pos (N + 1 + j.val)) (w j))
  have hA_ge_one : (1 : ℝ) ≤ weighted_window d w a (N + 1) := by
    have hA_ge_exp :
        Real.exp ((((N + 1) + 1 : ℕ) : ℝ)) ≤ weighted_window d w a (N + 1) := by
      exact hlowerN (N + 1) le_rfl
    exact (Real.one_le_exp (by positivity)).trans hA_ge_exp
  have hlog_nonneg : 0 ≤ Real.log (weighted_window d w a (N + 1)) :=
    Real.log_nonneg hA_ge_one
  have hfactor_nonneg :
      0 ≤ Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) := by
    exact mul_nonneg hCexp.le (Real.rpow_nonneg hlog_nonneg (1 + eta))
  have hterminal_small :
      Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) *
          ((a (Q + 1) : ℝ) ^ (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon := by
    have hQ_Rkernel : Rkernel ≤ Q := by omega
    have hkernel_small := hRkernel Q hQ_Rkernel
    have hnBig_le_Q : nBig ≤ Q := by omega
    have hpeak_big := hpeakQ nBig hnBig_le_Q
    let L : ℝ := Real.log (a (Q + 1) : ℝ)
    let den : ℝ := ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)
    have hden_pos : 0 < den := by
      dsimp [den]
      positivity
    have hpeak_den_pos : 0 < 1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) := by positivity
    have hpeak_den_ge_one : (1 : ℝ) ≤ 1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) := by
      have hinv_nonneg : 0 ≤ ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) := by positivity
      linarith
    have hterminal_ratio_gt_one : 1 < L / c ^ (Q + 1) := by
      have hlt_div : 1 < (L / c ^ (Q + 1)) /
          (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹)) := by
        exact lt_trans hlog_nBig (by simpa [L] using hpeak_big)
      have hden_lt : 1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) < L / c ^ (Q + 1) :=
        by simpa using (lt_div_iff₀ hpeak_den_pos).1 hlt_div
      exact lt_of_le_of_lt hpeak_den_ge_one hden_lt
    have hcpow_Q_pos : 0 < c ^ (Q + 1) := pow_pos hc_pos (Q + 1)
    have hL_gt_cpow : c ^ (Q + 1) < L := by
      simpa using (lt_div_iff₀ hcpow_Q_pos).1 hterminal_ratio_gt_one
    have hL_pos : 0 < L := lt_trans hcpow_Q_pos hL_gt_cpow
    have hterminal_pos : 0 < (a (Q + 1) : ℝ) := by exact_mod_cast ha_pos (Q + 1)
    have hkernel_le_y : kernel Q ≤ den⁻¹ * L := by
      have hmain := div_le_div_of_nonneg_right hL_gt_cpow.le hden_pos.le
      dsimp [kernel, den] at hmain ⊢
      norm_num at hmain ⊢
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmain
    have hQ_Rden : Rden ≤ Q := by omega
    have hden_le_kernel := hRden Q hQ_Rden
    have hactual_le_kernel :
        Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) *
            ((a (Q + 1) : ℝ) ^ (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) ≤
          Kkernel * (kernel Q) ^ (m : ℝ) * Real.exp (-(1 / 2 : ℝ) * kernel Q) := by
      have hW_pos_nat : 0 < W :=
        weighted_local_peak_weight_positive (d := d) (W := W) (w := w) (c := c) hW hc
      let B : ℝ := (d : ℝ) * (W : ℝ)
      have hB_pos : 0 < B := by
        dsimp [B]
        exact mul_pos (by exact_mod_cast hd) (by exact_mod_cast hW_pos_nat)
      have hB_nonneg : 0 ≤ B := hB_pos.le
      have hB_ge_one : (1 : ℝ) ≤ B := by
        have hd_one : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have hW_one : (1 : ℝ) ≤ W := by exact_mod_cast hW_pos_nat
        dsimp [B]
        simpa using mul_le_mul hd_one hW_one (by norm_num : (0 : ℝ) ≤ 1)
          (by exact_mod_cast Nat.zero_le d)
      have hL_ge_one : (1 : ℝ) ≤ L := by
        have hcpow_gt_one : (1 : ℝ) < c ^ (Q + 1) := by
          exact one_lt_pow₀ hc_gt_one (Nat.succ_ne_zero Q)
        exact (le_of_lt hcpow_gt_one).trans hL_gt_cpow.le
      have hBL_ge_one : (1 : ℝ) ≤ B * L := by nlinarith [hB_ge_one, hL_ge_one]
      have hlogA_le_BL : Real.log (weighted_window d w a (N + 1)) ≤ B * L := by
        have hlogA_eq : Real.log (weighted_window d w a (N + 1)) =
            ∑ j : Fin d, (w j : ℝ) * Real.log (a (N + 1 + j.val) : ℝ) := by
          dsimp [weighted_window]
          rw [Real.log_prod]
          · simp [Real.log_pow]
          · intro j _
            exact pow_ne_zero (w j) (by
              have hpos : 0 < (a (N + 1 + j.val) : ℝ) := by exact_mod_cast ha_pos (N + 1 + j.val)
              exact hpos.ne')
        have hidx_log_le : ∀ j : Fin d, Real.log (a (N + 1 + j.val) : ℝ) ≤ L := by
          intro j
          by_cases hterm_idx : N + 1 + j.val = Q + 1
          · simpa [L, hterm_idx]
          · have hidx_le_Q : N + 1 + j.val ≤ Q := by
              dsimp [N] at hterm_idx ⊢
              omega
            have hpeak_idx := hpeakQ (N + 1 + j.val) hidx_le_Q
            have hcpow_idx_pos : 0 < c ^ (N + 1 + j.val) := pow_pos hc_pos _
            have hcpow_idx_le : c ^ (N + 1 + j.val) ≤ c ^ (Q + 1) := by
              exact pow_le_pow_right₀ hc_gt_one.le (by omega)
            have hright_le :
                (L / c ^ (Q + 1)) / (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹)) ≤
                  L / c ^ (Q + 1) := by
              have hA_nonneg : 0 ≤ L / c ^ (Q + 1) := by positivity
              exact (div_le_iff₀ hpeak_den_pos).2 (by
                nlinarith [hA_nonneg, hpeak_den_ge_one])
            have hdiv_le : Real.log (a (N + 1 + j.val) : ℝ) / c ^ (N + 1 + j.val) ≤
                L / c ^ (Q + 1) := by
              exact (le_of_lt (by simpa [L] using hpeak_idx)).trans hright_le
            have hlog_le_scaled : Real.log (a (N + 1 + j.val) : ℝ) ≤
                (L / c ^ (Q + 1)) * c ^ (N + 1 + j.val) := by
              exact (div_le_iff₀ hcpow_idx_pos).1 hdiv_le
            have hscaled_le : (L / c ^ (Q + 1)) * c ^ (N + 1 + j.val) ≤ L := by
              have hL_div_nonneg : 0 ≤ L / c ^ (Q + 1) := by positivity
              calc
                (L / c ^ (Q + 1)) * c ^ (N + 1 + j.val) ≤
                    (L / c ^ (Q + 1)) * c ^ (Q + 1) := by
                  exact mul_le_mul_of_nonneg_left hcpow_idx_le hL_div_nonneg
                _ = L := by
                  field_simp [hcpow_Q_pos.ne']
            exact hlog_le_scaled.trans hscaled_le
        calc
          Real.log (weighted_window d w a (N + 1)) =
              ∑ j : Fin d, (w j : ℝ) * Real.log (a (N + 1 + j.val) : ℝ) := hlogA_eq
          _ ≤ ∑ j : Fin d, (W : ℝ) * L := by
            refine Finset.sum_le_sum ?_
            intro j _
            have hw_le : (w j : ℝ) ≤ W := by exact_mod_cast hW.1 j
            have hlog_idx_nonneg : 0 ≤ Real.log (a (N + 1 + j.val) : ℝ) := by
              have hone : (1 : ℝ) ≤ (a (N + 1 + j.val) : ℝ) := by exact_mod_cast ha_pos (N + 1 + j.val)
              exact Real.log_nonneg hone
            nlinarith [hw_le, hidx_log_le j, hlog_idx_nonneg, hL_pos]
          _ = B * L := by
            simp [B, Finset.sum_const, mul_assoc]
      let Y : ℝ := den⁻¹ * L
      have hY_pos : 0 < Y := by
        dsimp [Y]
        positivity
      have hY_nonneg : 0 ≤ Y := hY_pos.le
      have hkernel_le_Y : kernel Q ≤ Y := by simpa [Y] using hkernel_le_y
      have hterminal_eq :
          ((a (Q + 1) : ℝ) ^ (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) =
            Real.exp (-Y) := by
        rw [Real.rpow_def_of_pos hterminal_pos]
        dsimp [Y, den, L]
        congr 1
        ring
      have hr_nonneg : 0 ≤ 1 + eta := by linarith
      have hlog_pow_le :
          (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) ≤
            (B * L) ^ (m : ℝ) := by
        calc
          (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) ≤
              (B * L) ^ (1 + eta) :=
            Real.rpow_le_rpow hlog_nonneg hlogA_le_BL hr_nonneg
          _ ≤ (B * L) ^ (m : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hBL_ge_one hm_eta
      have hL_eq : L = den * Y := by
        dsimp [Y]
        field_simp [hden_pos.ne']
      have hBL_pow_eq : (B * L) ^ (m : ℝ) = B ^ (m : ℝ) * den ^ (m : ℝ) * Y ^ (m : ℝ) := by
        rw [hL_eq]
        rw [Real.mul_rpow hB_nonneg (mul_nonneg hden_pos.le hY_nonneg)]
        rw [Real.mul_rpow hden_pos.le hY_nonneg]
        ring
      have hYpow_le : Y ^ (m : ℝ) ≤ ((2 : ℝ) * (m : ℝ)) ^ (m : ℝ) * Real.exp ((1 / 2 : ℝ) * Y) := by
        have hraw := ProbabilityTheory.rpow_abs_le_mul_exp_abs Y hm_nonneg
          (by norm_num : (1 / 2 : ℝ) ≠ 0)
        have hhalf_pos : 0 < (1 / 2 : ℝ) := by norm_num
        simpa [abs_of_nonneg hY_nonneg, abs_of_pos hhalf_pos, div_eq_mul_inv,
          mul_comm, mul_left_comm, mul_assoc] using hraw
      have hden_le_kernel' : den ≤ kernel Q := by simpa [den] using hden_le_kernel
      have hkernel_nonneg : 0 ≤ kernel Q := le_trans hden_pos.le hden_le_kernel'
      have hden_pow_le : den ^ (m : ℝ) ≤ (kernel Q) ^ (m : ℝ) :=
        Real.rpow_le_rpow hden_pos.le hden_le_kernel' hm_nonneg
      have hexp_half : Real.exp ((1 / 2 : ℝ) * Y) * Real.exp (-Y) = Real.exp (-(1 / 2 : ℝ) * Y) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hexp_le : Real.exp (-(1 / 2 : ℝ) * Y) ≤ Real.exp (-(1 / 2 : ℝ) * kernel Q) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hkernel_le_Y]
      calc
        Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) *
            ((a (Q + 1) : ℝ) ^ (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) =
            Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) * Real.exp (-Y) := by
          rw [hterminal_eq]
        _ ≤ Cexp * (B * L) ^ (m : ℝ) * Real.exp (-Y) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_pow_le hCexp.le) (Real.exp_pos (-Y)).le
        _ = Cexp * (B ^ (m : ℝ) * den ^ (m : ℝ) * Y ^ (m : ℝ)) * Real.exp (-Y) := by
          rw [hBL_pow_eq]
        _ ≤ Cexp * (B ^ (m : ℝ) * den ^ (m : ℝ) *
              (((2 : ℝ) * (m : ℝ)) ^ (m : ℝ) * Real.exp ((1 / 2 : ℝ) * Y))) *
            Real.exp (-Y) := by
          gcongr
        _ = Cexp * B ^ (m : ℝ) * ((2 : ℝ) * (m : ℝ)) ^ (m : ℝ) *
              den ^ (m : ℝ) * Real.exp (-(1 / 2 : ℝ) * Y) := by
          calc
            Cexp * (B ^ (m : ℝ) * den ^ (m : ℝ) *
                (((2 : ℝ) * (m : ℝ)) ^ (m : ℝ) * Real.exp ((1 / 2 : ℝ) * Y))) *
                Real.exp (-Y) =
                Cexp * B ^ (m : ℝ) * ((2 : ℝ) * (m : ℝ)) ^ (m : ℝ) *
                  den ^ (m : ℝ) * (Real.exp ((1 / 2 : ℝ) * Y) * Real.exp (-Y)) := by
              ring
            _ = Cexp * B ^ (m : ℝ) * ((2 : ℝ) * (m : ℝ)) ^ (m : ℝ) *
                den ^ (m : ℝ) * Real.exp (-(1 / 2 : ℝ) * Y) := by
              rw [hexp_half]
        _ ≤ Cexp * B ^ (m : ℝ) * ((2 : ℝ) * (m : ℝ)) ^ (m : ℝ) *
              (kernel Q) ^ (m : ℝ) * Real.exp (-(1 / 2 : ℝ) * kernel Q) := by
          gcongr
        _ = Kkernel * (kernel Q) ^ (m : ℝ) * Real.exp (-(1 / 2 : ℝ) * kernel Q) := by
          simp [Kkernel, B, mul_assoc]
    exact lt_of_le_of_lt hactual_le_kernel hkernel_small
  refine ⟨N, hN_ge_M, hlowerN, ?_⟩
  calc
    (denominator_product W a (N + d - 1) : ℝ) *
        (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
          weighted_window d w a (N + 1)) =
        Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) *
          ((denominator_product W a (N + d - 1) : ℝ) /
            weighted_window d w a (N + 1)) := by
      field_simp [hA_pos.ne']
    _ ≤ Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) *
        ((a (Q + 1) : ℝ) ^ (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) := by
      exact mul_le_mul_of_nonneg_left hquot_le hfactor_nonneg
    _ < epsilon := hterminal_small

@[blueprint "lem:weighted-tail-polylog-smallness-from-failed-exponential"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Put $A_n=\operatorname{weighted\_window}(d,w,a,n)$,
    $D_m=\operatorname{denominator\_product}(W,a,m)$, and
    $T_N=\operatorname{weighted\_tail}(d,w,a,b,N)$. Assume $0<d$, that $W$ is the
    maximum of the weights $w$, that the last weight is positive, that $c$ is the unique
    positive root of $\operatorname{weight\_polynomial}(d,w,W)$, that $a$ and $b$ are
    positive integer sequences, and that $a$ is monotone. Assume that there are real
    numbers $\eta_0$ and $\tau$ such that $0<\eta_0<\tau$,
    $b_n\le (n+1)^{\eta_0}$ for every $n$, and
    $(n+1)^{1+\tau}\le A_n$ for every $n$. Assume also that $a$ is normalized-unbounded
    with respect to $c$, and that it is not the case that for every $C,\theta>0$ and
    every $\epsilon>0$ there are frequently many $N$ at $\operatorname{atTop}$ with
    $D_{N+d-1}C/A_{N+1}^{\theta}<\epsilon$. Fix $C_{\rm poly}>0$ and $\theta>0$ such
    that $T_N\le C_{\rm poly}/A_{N+1}^{\theta}$ for every $N$.

    Let $\eta\ge0$, let $C_{\rm exp}>0$, and let $\epsilon>0$. Assume
    $b_n\le(n+1)^\eta$ for every $n$, assume that there are frequently many $N$ at
    $\operatorname{atTop}$ such that $\exp(n+1)\le A_n$ for every $n\ge N+1$, and assume
    that there are not frequently many such $N$ which also satisfy
    \[
      D_{N+d-1}\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}<\epsilon.
    \]
    Then, eventually in $N$ at $\operatorname{atTop}$, if
    $\exp(n+1)\le A_n$ for every $n\ge N+1$, then
    \[
      D_{N+d-1}\frac{C_{\rm poly}}{A_{N+1}^{\theta}}<\epsilon/3
      \quad\text{and}\quad
      D_{N+d-1}\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}<\epsilon/3.
    \] -/)
  (proof := /-- Apply
    \cref{lem:weighted-tail-exponential-alternative-from-frequent-lower-growth} with the
    hypotheses $0<d$, maximality of $W$, the root condition for $c$, positivity of $a$,
    normalized unboundedness of $a$ with respect to $c$, $\eta\ge0$, $C_{\rm exp}>0$,
    $\epsilon>0$, and the frequent exponential lower-growth hypothesis. This gives
    frequently many $N$ satisfying both the exponential lower-growth premise and the
    exponential transition estimate at level $\epsilon$, contradicting the hypothesis
    that this frequent alternative fails. The desired eventual conditional statement
    follows from this contradiction. -/)
  (title := /-- Conditional polylog smallness from the failed exponential branch -/)
  (latexEnv := "lemma")]
lemma weighted_tail_polylog_smallness_from_failed_exponential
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
    {eta Cexp epsilon : ℝ}
    (heta : 0 ≤ eta)
    (hCexp : 0 < Cexp)
    (hb_eta : ∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta))
    (hepsilon : 0 < epsilon)
    (hlower_freq : ∃ᶠ N : ℕ in Filter.atTop,
      ∀ n : ℕ, N + 1 ≤ n →
        Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n)
    (hnot_exp : ¬ (∃ᶠ N : ℕ in Filter.atTop,
      (∀ n : ℕ, N + 1 ≤ n →
        Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) ∧
      (denominator_product W a (N + d - 1) : ℝ) *
          (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
            weighted_window d w a (N + 1)) < epsilon)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (∀ n : ℕ, N + 1 ≤ n →
        Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) →
      (denominator_product W a (N + d - 1) : ℝ) *
          (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
      (denominator_product W a (N + d - 1) : ℝ) *
          (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
            weighted_window d w a (N + 1)) < epsilon / 3 := by
  have hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (∀ n : ℕ, N + 1 ≤ n →
        Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) ∧
      (denominator_product W a (N + d - 1) : ℝ) *
          (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
            weighted_window d w a (N + 1)) < epsilon :=
    weighted_tail_exponential_alternative_from_frequent_lower_growth
      (d := d) (W := W) (w := w) (a := a) (c := c)
      hd hW hc ha_pos hgrowth heta hCexp hepsilon hlower_freq
  exact False.elim (hnot_exp hfreq)

@[blueprint "lem:weighted-tail-simultaneous-polylog-smallness"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Put $A_n=\operatorname{weighted\_window}(d,w,a,n)$,
    $D_m=\operatorname{denominator\_product}(W,a,m)$, and
    $T_N=\operatorname{weighted\_tail}(d,w,a,b,N)$. Assume $0<d$, that $W$ is the
    maximum of the weights $w$, that the last weight is positive, that $c$ is the
    unique positive root of $\operatorname{weight\_polynomial}(d,w,W)$, that $a$ and
    $b$ are positive integer sequences, and that $a$ is monotone. Assume that there
    are real numbers $\eta_0$ and $\tau$ such that $0<\eta_0<\tau$,
    $b_n\le (n+1)^{\eta_0}$ for every $n$, and $(n+1)^{1+\tau}\le A_n$ for every
    $n$. Assume also that $a$ is normalized-unbounded with respect to $c$, and that it
    is not the case that for every $C,\theta>0$ and every $\epsilon>0$ there are
    frequently many $N$ at $\operatorname{atTop}$ with
    $D_{N+d-1}C/A_{N+1}^{\theta}<\epsilon$. Fix positive constants $C_{\rm poly}$ and
    $\theta$ such that $T_N\le C_{\rm poly}/A_{N+1}^{\theta}$ holds for every $N$.

    Then, for every real $\eta$ and $C_{\rm exp}$ with $\eta\ge0$ and
    $C_{\rm exp}>0$, if $b_n\le(n+1)^\eta$ for every $n$, then for every
    $\epsilon>0$, if there are frequently many $N$ at $\operatorname{atTop}$ such that
    $\exp(n+1)\le A_n$ for every $n\ge N+1$, and if there are not frequently many such
    $N$ which also satisfy
    $D_{N+d-1}C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1}<\epsilon$, then eventually in
    $N$ at $\operatorname{atTop}$, every index satisfying the exponential lower-growth
    premise $\exp(n+1)\le A_n$ for all $n\ge N+1$ also satisfies
    \[
      D_{N+d-1}\frac{C_{\rm poly}}{A_{N+1}^{\theta}}<\epsilon/3,
      \qquad
      D_{N+d-1}\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}<\epsilon/3.
    \] -/)
  (proof := /-- Fix $\eta$, $C_{\rm exp}$, and $\epsilon$ satisfying the stated
    positivity and numerator-growth hypotheses. Assume that the exponential lower-growth
    premise is frequent at $\operatorname{atTop}$ and that the matching exponential
    frequent-at-top alternative fails at level $\epsilon$. The implication
    \cref{lem:weighted-tail-polylog-smallness-from-failed-exponential} applies with the
    same weighted data, the same failed polynomial alternative, the same constants
    $C_{\rm poly}$ and $\theta$, the same pointwise polynomial tail majorant, and these
    lower-growth and failure hypotheses. It returns exactly the eventual conditional
    assertion that every sufficiently large index satisfying the exponential lower-growth
    premise has both the polynomial transition term and the logarithmic transition term
    $<\epsilon/3$. -/)
  (title := /-- Conditional polynomial-logarithmic smallness in the mixed branch -/)
  (latexEnv := "lemma")]
lemma weighted_tail_simultaneous_polylog_smallness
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
          ∀ n : ℕ, N + 1 ≤ n →
            Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) →
        (¬ (∃ᶠ N : ℕ in Filter.atTop,
          (∀ n : ℕ, N + 1 ≤ n →
            Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) ∧
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                weighted_window d w a (N + 1)) < epsilon)) →
        ∀ᶠ N : ℕ in Filter.atTop,
          (∀ n : ℕ, N + 1 ≤ n →
            Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) →
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                weighted_window d w a (N + 1)) < epsilon / 3 := by
  intro eta Cexp heta hCexp hb_eta epsilon hepsilon hlower_freq hnot_exp
  exact
    weighted_tail_polylog_smallness_from_failed_exponential
      (d := d) (W := W) (w := w) (a := a) (b := b) (c := c)
      (eta := eta) (Cexp := Cexp) (epsilon := epsilon)
      hd hW hlast hc ha_pos hb_pos ha_mono hpoly hgrowth hnot_poly
      Cpoly theta hCpoly htheta htail_bound
      heta hCexp hb_eta hepsilon hlower_freq hnot_exp

@[blueprint "lem:weighted-tail-mixed-smallness-synthesis"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Write $A_n=\operatorname{weighted\_window}(d,w,a,n)$ and
    $D_m=\operatorname{denominator\_product}(W,a,m)$. Assume $0<d$, that $W$ is the
    maximum of the weights $w$, that the last weight is positive, that $c$ is the unique
    positive root of $\operatorname{weight\_polynomial}(d,w,W)$, that $a$ and $b$ are
    positive integer sequences, and that $a$ is monotone. Assume also that there are
    real numbers $0<\eta_0<\tau$ such that $b_n\le (n+1)^{\eta_0}$ and
    $(n+1)^{1+\tau}\le A_n$ for every $n$, that $a$ is normalized-unbounded with respect
    to $c$, and that the polynomial frequent-at-top alternative fails: it is not the case
    that for every $C,\theta>0$ and every $\epsilon>0$ there are arbitrarily large $N$
    with $D_{N+d-1}C/A_{N+1}^{\theta}<\epsilon$.

    Then there exist $C_{\rm poly},\theta>0$ such that
    $\operatorname{weighted\_tail}(d,w,a,b,N)\le C_{\rm poly}/A_{N+1}^{\theta}$ for every
    $N$, and the following assertion holds. For every $\eta\ge0$, every
    $C_{\rm exp}>0$, and every $\epsilon>0$, assuming $b_n\le(n+1)^\eta$ for every $n$,
    if the exponential lower-growth premise $e^{n+1}\le A_n$ for all $n\ge N+1$ holds
    for arbitrarily large $N$, and if the matching exponential alternative fails, namely
    it is not true that there are arbitrarily large $N$ for which this same lower-growth
    premise holds and
    $D_{N+d-1}C_{\rm exp}(\log A_{N+1})^{1+\eta}/A_{N+1}<\epsilon$, then there are
    arbitrarily large $N$ with witnesses $P,Q\in\mathbb N$ such that $N+1\le P$,
    $P+d-1\le Q$,
    \[
      \frac{\log a_k}{c^k}<
      \frac{\log a_{Q+1}/c^{Q+1}}{1+((Q+1)^2)^{-1}}
      \qquad(P\le k\le Q),
    \]
    and
    \[
      D_{N+d-1}\left(
        \frac{C_{\rm poly}}{A_{N+1}^{\theta}}
        +\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}
        +a_{Q+1}^{-((Q+1)^2+1)^{-1}}
      \right)<\epsilon .
    \] -/)
  (proof := /-- Apply the conditional transition-range package
    \cref{lem:weighted-tail-transition-ranges} to the present weighted data and to the
    negated polynomial alternative. This gives positive constants $C_{\rm poly}$ and
    $\theta$, a polynomial tail majorant for these constants, and a conditional mixed
    estimate which only requires transition input at the chosen level. Now fix an
    admissible numerator exponent, a positive logarithmic-tail constant, and
    $\epsilon>0$. Assume that the exponential lower-growth premise is frequent at
    $\operatorname{atTop}$ and that the matching exponential frequent-at-top assertion
    fails. The conditional smallness lemma
    \cref{lem:weighted-tail-simultaneous-polylog-smallness}, applied with the same
    constants $C_{\rm poly}$ and $\theta$ and with this frequent lower-growth
    hypothesis, gives eventual transition smallness at every sufficiently large
    lower-growth index. Intersecting this eventual conditional
    assertion with the frequent lower-growth set supplies arbitrarily large $N$ at which
    both the polynomial and logarithmic transition terms are $<\epsilon/3$. With this
    input, \cref{lem:weighted-tail-transition-input-existence} gives logarithmic peak
    ranges for which the polynomial term, logarithmic term, and terminal gain term are
    all $<\epsilon/3$. Feeding those ranges into
    \cref{lem:weighted-tail-transition-ranges} yields the asserted mixed smallness
    estimate. -/)
  (title := /-- Synthesis of the conditional mixed weighted-tail alternative -/)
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
          (∃ᶠ N : ℕ in Filter.atTop,
            ∀ n : ℕ, N + 1 ≤ n →
              Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) →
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
                  (Cpoly / (weighted_window d w a (N + 1)) ^ theta +
                    Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                      weighted_window d w a (N + 1) +
                    (a (Q + 1) : ℝ) ^
                      (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon := by
  rcases
    weighted_tail_transition_ranges
      (d := d) (W := W) (w := w) (a := a) (b := b) (c := c)
      hd hW hlast hc ha_pos hb_pos ha_mono hpoly hgrowth hnot_poly with
    ⟨Cpoly, theta, hCpoly, htheta, htail_bound, htransition⟩
  refine ⟨Cpoly, theta, hCpoly, htheta, htail_bound, ?_⟩
  intro eta Cexp heta hCexp hb_eta epsilon hepsilon hlower_freq hnot_exp
  have hsmall_eventual :
      ∀ᶠ N : ℕ in Filter.atTop,
        (∀ n : ℕ, N + 1 ≤ n →
          Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) →
        (denominator_product W a (N + d - 1) : ℝ) *
            (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
        (denominator_product W a (N + d - 1) : ℝ) *
            (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
              weighted_window d w a (N + 1)) < epsilon / 3 := by
    exact
      weighted_tail_simultaneous_polylog_smallness
        (d := d) (W := W) (w := w) (a := a) (b := b) (c := c)
        hd hW hlast hc ha_pos hb_pos ha_mono hpoly hgrowth hnot_poly
        Cpoly theta hCpoly htheta htail_bound
        eta Cexp heta hCexp hb_eta epsilon hepsilon hlower_freq hnot_exp
  have hboth_freq :
      ∃ᶠ N : ℕ in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) *
            (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 ∧
        (denominator_product W a (N + d - 1) : ℝ) *
            (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
              weighted_window d w a (N + 1)) < epsilon / 3 := by
    exact hlower_freq.mp hsmall_eventual
  have hpoly_freq :
      ∃ᶠ N : ℕ in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) *
            (Cpoly / (weighted_window d w a (N + 1)) ^ theta) < epsilon / 3 := by
    exact hboth_freq.mono (fun N hN => hN.1)
  have hinput :=
    weighted_tail_transition_input_existence
      (d := d) (W := W) (w := w) (a := a) (b := b) (c := c)
      hd hW hlast hc ha_pos hb_pos ha_mono hpoly hgrowth hnot_poly
      Cpoly theta hCpoly htheta htail_bound
      eta Cexp heta hCexp hb_eta epsilon hepsilon hpoly_freq hboth_freq hnot_exp
  exact htransition eta Cexp heta hCexp hb_eta epsilon hepsilon hnot_exp hinput

@[blueprint "lem:weighted-subexponential-anchors-from-failed-lower-growth"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, and let $a:\mathbb N\to\mathbb N$. Assume that
    $0<d$, that the last weight of $w$ is positive, that $a_n>0$ for every
    $n\in\mathbb N$, and that $a$ is non-decreasing. Assume also that it is not
    frequent at $\operatorname{atTop}$ in $N\in\mathbb N$ that, for every
    $n\in\mathbb N$ with $N+1\le n$,
    \[
      \exp(n+1)\le\operatorname{weighted\_window}(d,w,a,n).
    \]
    Then it is frequent at $\operatorname{atTop}$ in $P\in\mathbb N$ that
    $(a_P:\mathbb R)<\exp(P+1)$. -/)
  (proof := /-- Fix a lower bound $M$. If the lower-growth tail condition held from
    $M$ onward, then it would hold frequently at $\operatorname{atTop}$: for every
    $N$, the larger bound $\max\{M,N\}$ satisfies the same tail condition. This
    contradicts the assumed negation, so there is an index $R$ with $M+1\le R$ for
    which $\operatorname{weighted\_window}(d,w,a,R)<\exp(R+1)$. Choose
    $j_*\in\operatorname{Fin}(d)$ with $j_*+1=d$; this is possible because $0<d$, and
    \cref{def:last-weight-positive} gives $1\le w_{j_*}$. By
    \cref{def:positive-nat-seq}, every factor in the product defining
    \cref{def:weighted-window} is at least $1$, so
    $a_{R+j_*}^{w_{j_*}}$ is at most the failed window. Since $w_{j_*}\ne0$ and
    $(a_{R+j_*}:\mathbb R)\ge1$, this gives
    $(a_{R+j_*}:\mathbb R)<\exp(R+1)\le \exp(R+j_*+1)$. Taking $P=R+j_*$ gives
    $P\ge M$ and the required frequent-at-$\operatorname{atTop}$ conclusion. -/)
  (title := /-- Failed lower growth gives subexponential anchors -/)
  (latexEnv := "lemma")]
lemma weighted_subexponential_anchors_from_failed_lower_growth
    {d W : ℕ} {w : Fin d → ℕ} {a : ℕ → ℕ}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (ha_pos : positive_nat_seq a)
    (ha_mono : Monotone a)
    (hlower_not_freq : ¬ (∃ᶠ N : ℕ in Filter.atTop,
      ∀ n : ℕ, N + 1 ≤ n →
        Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n)) :
    ∃ᶠ P : ℕ in Filter.atTop,
      (a P : ℝ) < Real.exp (((P + 1 : ℕ) : ℝ)) := by
  classical
  rw [Filter.frequently_atTop]
  intro M
  have hnot_tail :
      ¬ (∀ n : ℕ, M + 1 ≤ n →
        Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) := by
    intro htail
    apply hlower_not_freq
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨max M N, le_max_right M N, ?_⟩
    intro n hn
    exact htail n (by omega)
  push_neg at hnot_tail
  obtain ⟨R, hR_ge, hR_fail⟩ := hnot_tail
  let j : Fin d := ⟨d - 1, by omega⟩
  have hj_last : j.val + 1 = d := by
    dsimp [j]
    omega
  have hj_weight : 1 ≤ w j := hlast j hj_last
  have hfactor_le_window :
      ((a (R + j.val) : ℝ) ^ (w j)) ≤ weighted_window d w a R := by
    let f : Fin d → ℝ := fun i => (a (R + i.val) : ℝ) ^ (w i)
    have hrest_one :
        (1 : ℝ) ≤ ∏ i ∈ (Finset.univ : Finset (Fin d)).erase j, f i := by
      refine Finset.one_le_prod ((Finset.univ : Finset (Fin d)).erase j) ?_
      intro i
      have hai : (1 : ℝ) ≤ (a (R + i.val) : ℝ) := by
        exact_mod_cast ha_pos (R + i.val)
      exact one_le_pow₀ hai
    have hf_nonneg : 0 ≤ f j := by
      have haj : (0 : ℝ) ≤ (a (R + j.val) : ℝ) := by
        exact_mod_cast Nat.zero_le (a (R + j.val))
      exact pow_nonneg haj (w j)
    have hf_le_mul : f j ≤ f j * ∏ i ∈ (Finset.univ : Finset (Fin d)).erase j, f i := by
      simpa using mul_le_mul_of_nonneg_left hrest_one hf_nonneg
    have hprod_eq :
        f j * (∏ i ∈ (Finset.univ : Finset (Fin d)).erase j, f i) = ∏ i : Fin d, f i := by
      simpa using
        (Finset.mul_prod_erase (Finset.univ : Finset (Fin d)) f (Finset.mem_univ j))
    calc
      ((a (R + j.val) : ℝ) ^ (w j)) = f j := rfl
      _ ≤ f j * ∏ i ∈ (Finset.univ : Finset (Fin d)).erase j, f i := hf_le_mul
      _ = weighted_window d w a R := by
        rw [hprod_eq]
        rfl
  have hfactor_lt_exp :
      ((a (R + j.val) : ℝ) ^ (w j)) < Real.exp (((R + 1 : ℕ) : ℝ)) :=
    lt_of_le_of_lt hfactor_le_window hR_fail
  have ha_anchor_one : (1 : ℝ) ≤ (a (R + j.val) : ℝ) := by
    exact_mod_cast ha_pos (R + j.val)
  have hj_weight_ne : w j ≠ 0 := by
    omega
  have ha_le_factor :
      (a (R + j.val) : ℝ) ≤ (a (R + j.val) : ℝ) ^ (w j) :=
    le_self_pow₀ ha_anchor_one hj_weight_ne
  refine ⟨R + j.val, by omega, ?_⟩
  exact lt_of_lt_of_le (lt_of_le_of_lt ha_le_factor hfactor_lt_exp)
    (Real.exp_le_exp_of_le (by exact_mod_cast (by omega : R + 1 ≤ R + j.val + 1)))

@[blueprint "def:weighted-case-c-recurrence-anchor-data"
  (statement := /-- This predicate records the concrete Case~C anchor data used in the
    proof of Proposition~\ref{prop:erdos1051}. For a tolerance $\epsilon>0$ and a lower
    threshold $M$, the indices $P,Q,R,N$ satisfy the source-paper relations: $P$ is the
    last subexponential anchor before the large Borel peak $R$, $Q$ is the first local
    peak after $P+d-1$, and $N=Q+1-d$ is the tail level. The predicate also records the
    source exponential lower-growth interval for the coordinates $a_n$ from $P+1$ through
    $R+1$, the local peak inequality at $Q$, and the two estimates corresponding to the
    Lean tail split from the first tail index $N+1$ through $R+1-d$ and the remaining
    tail after $R+1-d$. -/)
  (title := /-- Source Case C anchor and split data -/)
  (latexEnv := "definition")]
def weighted_case_c_recurrence_anchor_data
    (d W : ℕ) (w : Fin d → ℕ) (a b : ℕ → ℕ) (c epsilon : ℝ)
    (M P Q R N : ℕ) : Prop :=
  M ≤ P ∧ P ≤ N ∧ P + d - 1 ≤ Q ∧ Q ≤ R ∧ N = Q + 1 - d ∧
  (a P : ℝ) < Real.exp (((P + 1 : ℕ) : ℝ)) ∧
  (∀ n : ℕ, P + 1 ≤ n → n ≤ R + 1 →
    Real.exp (((n + 1 : ℕ) : ℝ)) ≤ (a n : ℝ)) ∧
  (∀ k : ℕ, P ≤ k → k ≤ Q →
    Real.log (a k : ℝ) / c ^ k <
      (Real.log (a (Q + 1) : ℝ) / c ^ (Q + 1)) /
        (1 + ((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹))) ∧
  (denominator_product W a (N + d - 1) : ℝ) *
      (∑ k ∈ Finset.Icc (N + 1) (R + 1 - d),
        (b k : ℝ) / weighted_window d w a k) < epsilon / 2 ∧
  (denominator_product W a (N + d - 1) : ℝ) *
      weighted_tail d w a b (R + 1 - d) < epsilon / 2

@[blueprint "lem:weighted-tail-case-c-recurrence-anchor-transition"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Assume that $d>0$, that $W$ is the maximum of the weights, that the
    last weight is positive, that $c$ is the unique positive root of the weighted
    polynomial, that $a$ and $b$ are positive integer sequences, and that $a$ is
    non-decreasing. Assume the polynomial numerator and denominator lower bounds, assume
    that $a$ is normalized-unbounded with respect to $c$, assume that the polynomial
    smallness alternative fails, and assume that there are frequently arbitrarily large
    subexponential anchors $P$ with $(a_P:\mathbb R)<\exp(P+1)$. Then for every
    $\epsilon>0$ and every threshold $M$ there are indices $P,Q,R,N$ carrying the
    source-paper Case~C recurrence-anchor data of
    \cref{def:weighted-case-c-recurrence-anchor-data}; in particular, $P$ is the
    subexponential anchor, $R$ is the later Borel peak, $Q$ is the first local peak after
    the anchor, and the finite and infinite pieces in the Lean zero-indexed tail split
    corresponding to $D_Qr_Q=\Sigma_1(R)+\Sigma_2(R)$ are each controlled. The same
    indices satisfy
    \[
      \operatorname{denominator\_product}(W,a,N+d-1)
      \operatorname{weighted\_tail}(d,w,a,b,N)<\epsilon .
    \] -/)
  (proof := /-- Fix $\epsilon>0$ and a threshold $M$. Work with
    $\mu_n=\log(a_n)/c^n$ and $\delta_n=(n+1)^{-2}$. The peak lemma
    \cref{lem:borel-peak-set-infinite} gives arbitrarily large indices $R$ for which
    $\mu_{R+1}$ is a Borel peak. Choose $R$ far enough that the finite exceptional
    estimates in Case~C have disappeared, that the last subexponential anchor before $R$
    is at least $M$, and that $R-P>d$. Let $P=P(R)$ be this last anchor, so
    $(a_P:\mathbb R)<\exp(P+1)$ and every index from $P+1$ through $R+1$ has the
    corresponding exponential lower growth. Let $Q$ be the first local peak in the
    interval $[P+d,R]$ and set $N=Q+1-d$. Minimality of $Q$ gives the bounded middle
    segment used in the paper, while the defining peak inequality at $Q$ is exactly the
    input needed for \cref{lem:weighted-local-peak}. Applying that lemma and then the
    quotient identity \cref{lem:denominator-product-local-window} converts the peak at
    $Q$ into the normalized denominator gain attached to
    $\operatorname{denominator\_product}(W,a,N+d-1)$.

    Split the normalized tail as the Lean zero-indexed counterpart of the source proof:
    the finite part runs from the first tail index $N+1$ through $R+1-d$, so its weighted
    windows are exactly the source windows up to $x_R$; the remaining part is the tail
    after $R+1-d$, corresponding to the source tail from $x_{R+1}$ onward. On the finite
    part, each index $k$ satisfies $P+1\le k$ and $k+d-1\le R$, so every coordinate in
    the weighted window lies in the source lower-growth interval; the positive last
    weight then forces the whole denominator window to dominate $\exp(k+1)$. Thus
    \cref{lem:weighted-tail-bound-exponential} estimates the sum by the
    logarithmic-over-window term, and the local denominator gain drives this contribution
    below $\epsilon/2$ once $R$ is chosen sufficiently large. On the remaining tail, the
    polynomial lower bound from the standing hypotheses and the
    negation of the polynomial-smallness alternative provide the input for
    \cref{lem:weighted-tail-bound-polynomial}; the Borel peak growth
    $\mu_{R+1}\to\infty$ makes this second contribution smaller than $\epsilon/2$ as
    well. These choices supply all clauses of the Case~C anchor-data predicate for
    $P,Q,R,N$, and the two half-estimates add to the claimed bound for the complete
    normalized tail at $N$. -/)
  (title := /-- Recurrence-anchor transition estimate for Case C -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_c_recurrence_anchor_transition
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
    (hsubexp : ∃ᶠ P : ℕ in Filter.atTop,
      (a P : ℝ) < Real.exp (((P + 1 : ℕ) : ℝ))) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∀ M : ℕ,
        ∃ P Q R N : ℕ,
          weighted_case_c_recurrence_anchor_data d W w a b c epsilon M P Q R N ∧
          (denominator_product W a (N + d - 1) : ℝ) *
            weighted_tail d w a b N < epsilon := by
  sorry_using [borel_peak_set_infinite, weighted_local_peak, denominator_product_local_window,
    weighted_tail_bound_exponential, weighted_tail_bound_polynomial]

@[blueprint "lem:weighted-tail-case-c-recurrence-anchor-construction"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Assume that $d>0$, that $W$ is the maximum of the weights, that the
    last weight is positive, that $c$ is the unique positive root of the weighted
    polynomial, that $a$ and $b$ are positive integer sequences, and that $a$ is
    non-decreasing. Assume the polynomial numerator and denominator lower bounds, assume
    that $a$ is normalized-unbounded with respect to $c$, and assume that the polynomial
    smallness alternative fails. If there are frequently arbitrarily large indices $P$ with
    $(a_P:\mathbb R)<\exp(P+1)$, then, for every $\epsilon>0$, there are frequently
    arbitrarily large $N$ such that
    \[
      \operatorname{denominator\_product}(W,a,N+d-1)
      \operatorname{weighted\_tail}(d,w,a,b,N)<\epsilon .
    \] -/)
  (proof := /-- Fix $\epsilon>0$. By
    \cref{lem:weighted-tail-case-c-recurrence-anchor-transition}, for every threshold
    $M$ there are indices $P,Q,R,N$ carrying the Case~C anchor data. In particular the
    anchor data includes $M\le P\le N$, so the produced $N$ is beyond the requested
    threshold, and it also includes the split estimates needed for
    $\operatorname{denominator\_product}(W,a,N+d-1)
    \operatorname{weighted\_tail}(d,w,a,b,N)<\epsilon$. This cofinal-in-$N$ formulation is
    exactly the assertion that such $N$ occur frequently in the filter
    $\operatorname{Filter.atTop}$. -/)
  (title := /-- Recurrence-anchor construction for Case C small tails -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_c_recurrence_anchor_construction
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
    (hsubexp : ∃ᶠ P : ℕ in Filter.atTop,
      (a P : ℝ) < Real.exp (((P + 1 : ℕ) : ℝ))) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ N : ℕ in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon := by
  sorry_using [weighted_tail_case_c_recurrence_anchor_transition]

@[blueprint "lem:weighted-tail-case-c-recurrence-anchor-bridge"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Assume that $d>0$, that $W$ is the maximum of the weights, that the
    last weight is positive, that $c$ is the unique positive root of the weighted
    polynomial, that $a$ and $b$ are positive integer sequences, and that $a$ is
    non-decreasing. Assume the polynomial numerator and denominator lower bounds, assume
    that $a$ is normalized-unbounded with respect to $c$, and assume that the polynomial
    smallness alternative fails. If there are frequently arbitrarily large indices $P$ with
    $(a_P:\mathbb R)<\exp(P+1)$, then, for every $\epsilon>0$, there are frequently
    arbitrarily large $N$ such that
    \[
      \operatorname{denominator\_product}(W,a,N+d-1)
      \operatorname{weighted\_tail}(d,w,a,b,N)<\epsilon .
    \] -/)
  (proof := /-- Apply the recurrence-anchor construction
    \cref{lem:weighted-tail-case-c-recurrence-anchor-construction}. It is stated with the
    same structural hypotheses, polynomial numerator and denominator bounds,
    normalized-unboundedness hypothesis, negated polynomial-smallness alternative, and
    subexponential-anchor hypothesis. Its conclusion is exactly the required frequent
    smallness of the normalized weighted tails. -/)
  (title := /-- Recurrence-anchor bridge for Case C small tails -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_c_recurrence_anchor_bridge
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
    (hsubexp : ∃ᶠ P : ℕ in Filter.atTop,
      (a P : ℝ) < Real.exp (((P + 1 : ℕ) : ℝ))) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ N : ℕ in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon := by
  sorry_using [weighted_tail_case_c_recurrence_anchor_construction]

@[blueprint "lem:weighted-tail-case-c-recurrence-anchor-source"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Assume that $d>0$, that $W$ is the maximum of the weights, that the
    last weight is positive, that $c$ is the unique positive root of the weighted
    polynomial, that $a$ and $b$ are positive integer sequences, and that $a$ is
    non-decreasing. Assume the polynomial numerator and denominator lower bounds, assume
    that $a$ is normalized-unbounded with respect to $c$, and assume that the polynomial
    smallness alternative fails. If there are frequently arbitrarily large indices $P$ with
    $(a_P:\mathbb R)<\exp(P+1)$, then, for every $\epsilon>0$, there are frequently
    arbitrarily large $N$ such that
    \[
      \operatorname{denominator\_product}(W,a,N+d-1)
      \operatorname{weighted\_tail}(d,w,a,b,N)<\epsilon .
    \] -/)
  (proof := /-- Apply \cref{lem:weighted-tail-case-c-recurrence-anchor-bridge}. It is
    stated with the same structural hypotheses, polynomial numerator and denominator
    bounds, normalized-unboundedness hypothesis, negated polynomial-smallness alternative,
    and subexponential-anchor hypothesis, and its conclusion is exactly the required
    frequent-at-top small weighted-tail estimate. -/)
  (title := /-- Case C recurrence-anchor source construction -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_c_recurrence_anchor_source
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
    (hsubexp : ∃ᶠ P : ℕ in Filter.atTop,
      (a P : ℝ) < Real.exp (((P + 1 : ℕ) : ℝ))) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ N : ℕ in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon := by
  sorry_using [weighted_tail_case_c_recurrence_anchor_bridge]

@[blueprint "lem:weighted-tail-case-c-from-subexponential-anchors"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Assume the structural hypotheses of the weighted irrationality
    theorem: $d>0$, $W$ is the maximum of the weights, the last weight is positive, $c$ is
    the unique positive root of the weighted polynomial, $a$ and $b$ are positive integer
    sequences, and $a$ is non-decreasing. Assume also the polynomial numerator and
    denominator lower bounds, the normalized-unboundedness of $a$ with respect to $c$, and
    the failure of the polynomial smallness alternative
    \[
      \forall C,\theta,\epsilon>0,\quad
      \exists^\infty N,\quad
      D_{N+d-1}\frac{C}{A_{N+1}^{\theta}}<\epsilon .
    \]
    If there are arbitrarily large indices $P$ with
    $(a_P:\mathbb R)<\exp(P+1)$, then, for every $\epsilon>0$, there are arbitrarily large
    $N$ such that
    \[
      D_{N+d-1}\operatorname{weighted\_tail}(d,w,a,b,N)<\epsilon .
    \] -/)
  (proof := /-- The recurrence-and-anchor source construction
    \cref{lem:weighted-tail-case-c-recurrence-anchor-source} is stated with exactly the
    present structural hypotheses, polynomial bounds, normalized-unboundedness hypothesis,
    negated polynomial smallness alternative, and subexponential-anchor hypothesis. Applying
    it gives the asserted frequent-at-top small-tail conclusion for every positive
    $\epsilon$. -/)
  (title := /-- Case C small tails from subexponential anchors -/)
  (latexEnv := "lemma")]
lemma weighted_tail_case_c_from_subexponential_anchors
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
    (hsubexp : ∃ᶠ P : ℕ in Filter.atTop,
      (a P : ℝ) < Real.exp (((P + 1 : ℕ) : ℝ))) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ N : ℕ in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon := by
  sorry_using [weighted_tail_case_c_recurrence_anchor_source]

@[blueprint "lem:weighted-tail-smallness-nonpolynomial-failed-lower-growth"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Assume $0<d$, that $W$ is the maximum of $w$, that the last weight is
    positive, that $c$ is the unique positive root of the weight polynomial attached to
    $(d,w,W)$, that $a$ and $b$ are positive natural-number sequences, and that $a$ is
    non-decreasing. Suppose that there are real numbers $\eta$ and $\tau$ with
    $0<\eta<\tau$ such that, for every $n\in\mathbb N$,
    \[
      b_n\le (n+1)^\eta,\qquad
      (n+1)^{1+\tau}\le \operatorname{weighted\_window}(d,w,a,n).
    \]
    Assume that $a$ is normalized-unbounded with respect to $c$. Suppose that the
    polynomial smallness alternative fails, namely it is not the case that for every
    $C,\theta,\epsilon>0$ there are frequently arbitrarily large $N$ such that
    \[
      \operatorname{denominator\_product}(W,a,N+d-1)
      \left(C/\operatorname{weighted\_window}(d,w,a,N+1)^\theta\right)<\epsilon .
    \]
    Assume that it is not frequently the case that
    $\exp(n+1)\le \operatorname{weighted\_window}(d,w,a,n)$ for every $n\ge N+1$. Then,
    for every $\epsilon>0$, there are frequently arbitrarily large $N$ for which
    \[
      \operatorname{denominator\_product}(W,a,N+d-1)
      \operatorname{weighted\_tail}(d,w,a,b,N)<\epsilon .
    \] -/)
  (proof := /-- First convert the failure of frequent exponential lower growth into
    arbitrarily large subexponential anchor indices by
    \cref{lem:weighted-subexponential-anchors-from-failed-lower-growth}. With these
    anchors available, all hypotheses of
    \cref{lem:weighted-tail-case-c-from-subexponential-anchors} are present: the structural
    hypotheses on the weights and the root, positivity and monotonicity of $a$, the
    polynomial numerator and denominator bounds, normalized unboundedness, and the failure
    of the polynomial smallness alternative. Applying that Case (C) lemma gives the
    desired frequent-at-top smallness of the normalized weighted tails. -/)
  (title := /-- Non-polynomial failed lower growth gives small weighted tails -/)
  (latexEnv := "lemma")]
lemma weighted_tail_smallness_nonpolynomial_failed_lower_growth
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
    (hlower_not_freq : ¬ (∃ᶠ N : ℕ in Filter.atTop,
      ∀ n : ℕ, N + 1 ≤ n →
        Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n)) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ N : ℕ in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon := by
  sorry_using [weighted_subexponential_anchors_from_failed_lower_growth,
    weighted_tail_case_c_from_subexponential_anchors]

@[blueprint "lem:weighted-tail-smallness-from-failed-lower-growth"
  (statement := /-- Let $d,W\in\mathbb N$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$, let $a,b:\mathbb N\to\mathbb N$, and let
    $c\in\mathbb R$. Assume $0<d$, that $W$ is the maximum of the weights, that the last
    weight is positive, that $c$ is the unique positive root of the associated weight
    polynomial, that $a$ and $b$ are positive integer sequences, and that $a$ is
    non-decreasing. Assume the polynomial numerator and denominator growth hypotheses and
    that $a_n^{1/c^n}$ is unbounded above. If the
    exponential lower-growth condition
    $\exp(n+1)\le \operatorname{weighted\_window}(d,w,a,n)$ for all $n\ge N+1$ is not
    frequent at $\operatorname{atTop}$, then the normalized weighted tails are arbitrarily
    small along a frequent set of indices. -/)
  (proof := /-- Split according to the polynomial smallness alternative. If it holds, then
    \cref{lem:weighted-tail-case-polynomial} applies to the present polynomial numerator
    and denominator growth hypotheses and gives the required frequent-at-top smallness of
    the normalized weighted tails. If it fails, all hypotheses of
    \cref{lem:weighted-tail-smallness-nonpolynomial-failed-lower-growth} are available:
    the structural hypotheses, the polynomial growth hypotheses, normalized unboundedness,
    the negated polynomial smallness alternative, and the assumed failure of frequent
    exponential lower growth. That lemma gives the same frequent-at-top small-tail
    conclusion. The two cases exhaust the alternatives, so the assertion follows. -/)
  (title := /-- Failed lower growth gives small weighted tails -/)
  (latexEnv := "lemma")]
lemma weighted_tail_smallness_from_failed_lower_growth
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
    (hlower_not_freq : ¬ (∃ᶠ N : ℕ in Filter.atTop,
      ∀ n : ℕ, N + 1 ≤ n →
        Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n)) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ N : ℕ in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon := by
  sorry_using [weighted_tail_case_polynomial,
    weighted_tail_smallness_nonpolynomial_failed_lower_growth]

@[blueprint "lem:weighted-tail-case-trichotomy"
  (statement := /-- Let $d,W\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$,
    let $a,b:\mathbb N\to\mathbb N$, and let $c\in\mathbb R$. Write
    $A_N=\prod_{j:\operatorname{Fin}(d)}a_{N+j}^{w_j}$,
    $D_M=\prod_{k=0}^{M}a_k^W$, and
    $T_N=\sum_{m\ge0}b_{N+1+m}/A_{N+1+m}$. Assume $0<d$, that $W$ is the maximum of
    the weights, that the last weight is positive, that $c$ is the unique positive root of
    the associated weight polynomial, that $a$ and $b$ are positive integer sequences, and
    that $a$ is non-decreasing. Suppose that there exist real numbers $\eta_0$ and
    $\tau_0$ with $0<\eta_0<\tau_0$ such that $b_n\le(n+1)^{\eta_0}$ and
    $(n+1)^{1+\tau_0}\le A_n$ for every $n\in\mathbb N$, and suppose that
    $a_n^{1/c^n}$ is unbounded above. Then either, for every $C,\theta>0$ and every
    $\epsilon>0$, the inequality
    \[
      D_{N+d-1}\frac{C}{A_{N+1}^{\theta}}<\epsilon
    \]
    holds for arbitrarily large $N$; or the exponential lower-growth alternative holds
    uniformly for every numerator exponent and logarithmic-tail constant; or there exist
    constants $C_{\rm poly},\theta>0$ such that
    $T_N\le C_{\rm poly}/A_{N+1}^{\theta}$ for every $N$ and the mixed peak alternative
    holds unconditionally for every admissible numerator exponent, logarithmic-tail
    constant, and tolerance; or, as an explicit final alternative, the normalized weighted
    tails themselves are arbitrarily small after multiplication by $D_{N+d-1}$. In the
    exponential alternative, for
    arbitrarily large $N$ one has $e^{n+1}\le A_n$ for every $n\ge N+1$ and
    \[
      D_{N+d-1}\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}<\epsilon,
    \]
    In the mixed alternative, for arbitrarily large $N$ there are $P,Q\in\mathbb N$ such
    that $N+1\le P$, $P+d-1\le Q$,
    \[
      \frac{\log a_k}{c^k}<
      \frac{\log a_{Q+1}/c^{Q+1}}{1+((Q+1)^2)^{-1}}
      \qquad(P\le k\le Q),
    \]
    and
    \[
      D_{N+d-1}\left(
        \frac{C_{\rm poly}}{A_{N+1}^{\theta}}
        +\frac{C_{\rm exp}(\log A_{N+1})^{1+\eta}}{A_{N+1}}
        +a_{Q+1}^{-((Q+1)^2+1)^{-1}}
      \right)<\epsilon .
    \] -/)
  (proof := /-- If the polynomial case-production alternative holds, it gives the first
    disjunct. If it fails, then \cref{lem:weighted-tail-mixed-smallness-synthesis}
    supplies positive constants $C_{\rm poly}$ and $\theta$, a polynomial tail majorant,
    and the mixed transition mechanism. For the non-polynomial branch, split on whether
    the exponential lower-growth premise is frequent at $\operatorname{atTop}$. If it is
    frequent, \cref{lem:weighted-tail-exponential-alternative-from-frequent-lower-growth}
    gives the exponential smallness alternative unless the mixed branch is selected, and
    the mixed branch is supplied by \cref{lem:weighted-tail-mixed-smallness-synthesis}.
    If the exponential lower-growth premise is not frequent, the non-polynomial
    failed-lower-growth branch recorded in
    \cref{lem:weighted-tail-smallness-from-failed-lower-growth} gives the final
    normalized-tail smallness alternative directly from the canonical hypotheses. -/)
  (title := /-- Trichotomy producing unconditional weighted-tail cases -/)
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
    (∀ eta Cexp : ℝ,
      0 ≤ eta → 0 < Cexp →
      (∀ n : ℕ, (b n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ eta)) →
      ∀ epsilon : ℝ, 0 < epsilon →
        ∃ᶠ N : ℕ in Filter.atTop,
          (∀ n : ℕ, N + 1 ≤ n →
            Real.exp (((n + 1 : ℕ) : ℝ)) ≤ weighted_window d w a n) ∧
          (denominator_product W a (N + d - 1) : ℝ) *
              (Cexp * (Real.log (weighted_window d w a (N + 1))) ^ (1 + eta) /
                weighted_window d w a (N + 1)) < epsilon) ∨
    (∃ Cpoly theta : ℝ, 0 < Cpoly ∧ 0 < theta ∧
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
                      (-(((((Q + 1 : ℕ) : ℝ) ^ (2 : ℕ)) + 1)⁻¹))) < epsilon) ∨
    (∀ epsilon : ℝ, 0 < epsilon →
      ∃ᶠ N : ℕ in Filter.atTop,
        (denominator_product W a (N + d - 1) : ℝ) * weighted_tail d w a b N < epsilon) := by
  sorry_using [weighted_tail_exponential_alternative_from_frequent_lower_growth,
    weighted_tail_mixed_smallness_synthesis,
    weighted_tail_smallness_from_failed_lower_growth]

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
  (proof := /-- Fix $\epsilon>0$. By \cref{lem:weighted-tail-case-trichotomy}, the
    hypotheses give four alternatives: the polynomial case-production alternative, the
    exponential lower-growth alternative, the mixed peak alternative, or the explicit
    normalized-tail smallness alternative.
    In the polynomial case, \cref{lem:weighted-tail-case-polynomial} applies the
    polynomial infinite-tail majorant and the supplied polynomial case hypothesis. In the
    pointwise case, choose the numerator exponent furnished by the growth hypotheses and
    the logarithmic-tail constant used in the proof of
    \cref{lem:weighted-tail-case-exponential}. Applying the pointwise alternative to this
    exponent, this constant, and the present $\epsilon$ gives the corresponding
    exponential frequent-at-top assertion, and
    \cref{lem:weighted-tail-case-exponential} gives the normalized-tail bound along
    arbitrarily large indices. In the mixed case,
    \cref{lem:weighted-tail-case-mixed} uses the supplied polynomial tail majorant,
    transition witnesses, and local denominator gain to give the same normalized-tail
    bound. In the remaining case, the trichotomy has already retained the desired
    normalized-tail smallness as an explicit alternative. Thus each branch of the
    trichotomy yields arbitrarily large $N$ satisfying the desired inequality in the
    canonical hypotheses of the weighted irrationality theorem. -/)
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
  sorry_using [weighted_tail_case_trichotomy, weighted_tail_case_polynomial,
    weighted_tail_case_exponential, weighted_tail_case_mixed]

@[blueprint "thm:erdos1051-general-irrationality"
  (statement := /-- Fix a positive integer $d$ and non-negative weights
    $w_0,\ldots,w_{d-1}$ with $w_{d-1}\ge1$. Let $W$ be their maximum, and let $c$ be the
    unique positive root of $P_w(X)=(X-1)\sum_jw_jX^j-WX^{d-1}$. If $a_n$ and $b_n$ are
    positive integer sequences, $a_n$ is non-decreasing, $b_n\le (n+1)^\eta$, the weighted
    denominator is at least $(n+1)^{1+\tau}$ for some $0<\eta<\tau$, and
    $a_n^{1/c^n}$ is unbounded, then the weighted series is irrational. -/)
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
  sorry_using [mahler_criterion, weighted_series_converges, weighted_partial_sums_integral,
    weighted_tail_product_liminf_zero]

@[blueprint "lem:erdos1051-general-irrationality-eventual"
  (statement := /-- Fix a positive integer $d$ and non-negative weights
    $w_0,\ldots,w_{d-1}$ with positive last weight and maximum $W$. Let $c$ be the unique
    positive root of the associated weighted polynomial. If $a_n$ and $b_n$ are positive
    integer sequences, $a_n$ is non-decreasing, $b_n\le(n+1)^\eta$ for every $n$, the
    weighted denominator is at least $(n+1)^{1+\tau}$ for all sufficiently large $n$ for
    some $0<\eta<\tau$, and $a_n^{1/c^n}$ is unbounded, then the weighted series is
    irrational. -/)
  (proof := /-- The series converges by \cref{lem:weighted-series-converges}, and the usual
    denominator multipliers make the finite partial sums integral by
    \cref{lem:weighted-partial-sums-integral}. If the sum were rational, then
    \cref{lem:mahler-criterion} would give an eventual positive lower bound for each
    denominator multiplier times the remaining tail. The eventual polynomial denominator
    hypothesis holds after some index $N_0$; choose all later Mahler indices beyond $N_0$.
    The proof of \cref{lem:weighted-tail-product-liminf-zero} uses only those later indices,
    so it still gives arbitrarily large tails for which the same normalized product is smaller
    than the Mahler lower bound. This contradiction proves irrationality, and the finitely many
    terms before $N_0$ play no role. -/)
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
  sorry_using [mahler_criterion, weighted_series_converges, weighted_partial_sums_integral,
    weighted_tail_product_liminf_zero]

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
    The limit hypothesis implies the corresponding normalized sequence is unbounded, and
    \cref{lem:sharp-growth-gives-general-bounds} supplies the required polynomial denominator
    bounds. Therefore \cref{thm:erdos1051-general-irrationality}, applied with numerator
    sequence identically $1$, proves irrationality of the all-ones weighted series. Finally,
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
  sorry_using [sharp_weights_are_one_fit_general, sharp_growth_gives_general_bounds,
    erdos1051_general_irrationality, weighted_series_ones_eq_unweighted]

@[blueprint "lem:sharp-irrationality-d-ge-two-from-general"
  (statement := /-- For $d\ge2$, the sharp irrationality statement is the all-ones special
    case of the weighted theorem. -/)
  (proof := /-- Use \cref{lem:sharp-weights-are-one-fit-general} to identify the all-ones
    polynomial root data. The sharp growth estimate of
    \cref{lem:sharp-growth-gives-general-bounds} supplies the numerator bound and the eventual
    all-ones denominator lower bound. Applying
    \cref{lem:erdos1051-general-irrationality-eventual} with numerator sequence identically
    $1$ gives irrationality of the weighted all-ones series, and
    \cref{lem:weighted-series-ones-eq-unweighted} converts that series into the unweighted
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
  sorry_using [sharp_weights_are_one_fit_general, sharp_growth_gives_general_bounds,
    erdos1051_general_irrationality_eventual, weighted_series_ones_eq_unweighted]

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

@[blueprint "thm:negative-common-prefix-completion-band-path"
  (statement := /-- Let $d\in\mathbb N$, let
    $\beta,\gamma,p:\mathbb N\to\mathbb N$, and assume that the interval
    $(\beta,\gamma)$ is admissible and that $p$ is bounded between $\beta$ and
    $\gamma$ coordinatewise. For every $N\in\mathbb N$ there is a finite set
    $G_N\subseteq(\mathbb N\to\mathbb N)$ with the following properties. Every
    $u\in G_N$ is a positive sequence, satisfies
    $\beta_n\le u_n\le\gamma_n$ for every $n$, and agrees with the prescribed prefix
    $p$ for every $n<N$. If $a:\mathbb N\to\mathbb N$ is positive, is bounded between
    $\beta$ and $\gamma$, and agrees with $p$ below $N$, then some $u\in G_N$ agrees
    with $a$ below $N+d$. Finally, any two elements of $G_N$ are joined inside $G_N$ by a
    finite chain whose successive steps change one coordinate $k$ with
    $N\le k<N+d$ by one unit and leave every other coordinate below $N+d$ fixed. -/)
  (proof := /-- Fix $N$ and write $L=N+d$. Use
    \cref{lem:negative-admissible-prefix-grid-path} to keep a finite ambient grid in
    scope, and use \cref{lem:negative-admissible-completion-band-path} to keep the
    beta-frozen completion band at the same level in scope. Form the finite product
    whose $i$th coordinate is the singleton
    $\{p_i\}$ for $i<N$ and the interval $[\beta_i,\gamma_i]$ for $N\le i<L$. Extend
    every such prefix by $\beta$ from $L$ onward. The pointwise bounds on $p$, together
    with \cref{def:interval-admissible} and \cref{def:positive-nat-seq}, show that each
    extension is positive, lies between $\beta$ and $\gamma$, and has prefix $p$ below
    $N$. If $a$ is a positive bounded sequence with this prefix, then its length-$L$
    prefix belongs to the product and its extension agrees with $a$ below $L$.
    For connectivity, put the sum of coordinatewise natural-number distances on two
    finite prefixes. Strong induction on this sum moves one differing coordinate one
    unit toward the target. Coordinates below $N$ cannot differ because both prefixes
    lie in singleton coordinates $\{p_i\}$, so each move occurs at some $k$ with
    $N\le k<L$. Extending the resulting finite prefix path gives the required chain in
    $G_N$. -/)
  (title := /-- Connectivity of completion bands with arbitrary common prefix -/)
  (latexEnv := "theorem")]
theorem negative_common_prefix_completion_band_path
    {d : Nat} {beta gamma pref : Nat -> Nat}
    (hadm : interval_admissible beta gamma)
    (hprefix_bounds : forall n : Nat, beta n <= pref n /\ pref n <= gamma n) :
    forall N : Nat,
      exists G : Set (Nat -> Nat),
        Set.Finite G /\
        (forall u : Nat -> Nat, G u ->
          positive_nat_seq u /\
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) /\
          (forall n : Nat, n < N -> u n = pref n)) /\
        (forall a : Nat -> Nat,
          positive_nat_seq a ->
          (forall n : Nat, beta n <= a n /\ a n <= gamma n) ->
          (forall n : Nat, n < N -> a n = pref n) ->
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
  let completionAmbient : Set (ℕ → ℕ) :=
    Classical.choose (negative_admissible_completion_band_path
      (d := d) (beta := beta) (gamma := gamma) hadm N)
  let completionGrid : Prop := Set.Finite completionAmbient
  have hcompletionGrid : completionGrid := by
    have hspec := Classical.choose_spec (negative_admissible_completion_band_path
      (d := d) (beta := beta) (gamma := gamma) hadm N)
    exact hspec.1
  let coordSet : Fin L → Finset ℕ := fun i =>
    if i.val < N then {pref i.val} else Finset.Icc (beta i.val) (gamma i.val)
  let prefixes : Finset (Fin L → ℕ) := Fintype.piFinset coordSet
  let extend : (Fin L → ℕ) → ℕ → ℕ := fun p n =>
    if h : n < L then p ⟨n, h⟩ else beta n
  let F : Finset (ℕ → ℕ) := prefixes.image extend
  let G : Set (ℕ → ℕ) := {u | u ∈ F ∧ parentGrid ∧ completionGrid}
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
    · have hpi : p i = pref i.val := by
        simpa [coordSet, hi] using hmem
      exact ⟨by simpa [hpi] using (hprefix_bounds i.val).1,
        by simpa [hpi] using (hprefix_bounds i.val).2⟩
    · exact Finset.mem_Icc.mp (by simpa [coordSet, hi] using hmem)
  have prefix_fixed :
      ∀ {p : Fin L → ℕ}, p ∈ prefixes →
        ∀ i : Fin L, i.val < N → p i = pref i.val := by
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
        (∀ n : ℕ, n < N → u n = pref n) := by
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
        (∀ n : ℕ, n < N → a n = pref n) →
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
      exact ⟨hmem, hparentGrid, hcompletionGrid⟩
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
      exact ⟨hmemF, hparentGrid, hcompletionGrid⟩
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

@[blueprint "def:negative-strict-nonterminal-edge-control"
  (statement := /-- For fixed interval data $\beta_n\le\gamma_n$, this predicate records
    the additional quantitative hypothesis needed to control one-coordinate adjacent
    moves at strict nonterminal coordinates of the level-$N$ completion band. It asserts
    that, after some level $N_0$, every pair of positive admissible sequences which
    differ by one at a coordinate $k$ with $N<k$ and $k+1<N+d$, and which agree at
    every other coordinate below $N+d$, has level-$N$ finite all-ones weighted partial
    sums whose absolute difference is at most the lower all-ones tail
    $\operatorname{weighted\_tail}(d,w,\beta,1,N)$. -/)
  (title := /-- Quantitative strict nonterminal edge control -/)
  (latexEnv := "definition")]
noncomputable def negative_strict_nonterminal_edge_control
    (d : Nat) (w : Fin d -> Nat) (beta gamma : Nat -> Nat) : Prop :=
  exists N0 : Nat,
    forall N : Nat, N0 <= N ->
      forall u v : Nat -> Nat,
        positive_nat_seq u ->
        positive_nat_seq v ->
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
        (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
        (exists k : Nat,
          N < k /\
          k + 1 < N + d /\
          ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
          (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
          |(∑ n ∈ Finset.range (N + 1),
              (1 : Real) / weighted_window d w u n) -
            (∑ n ∈ Finset.range (N + 1),
              (1 : Real) / weighted_window d w v n)| <=
            weighted_tail d w beta (fun _ : Nat => 1) N

@[blueprint "lem:negative-strict-nonterminal-edge-gap-le-tail"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have
    positive last weight, and let $\beta_n\le\gamma_n$ be admissible integer intervals
    whose lower weighted-window reciprocals are summable and whose negative-growth term
    tends to infinity. Assume in addition the strict nonterminal edge-control property of
    \cref{def:negative-strict-nonterminal-edge-control}. Then there is a level $N_0$
    such that, whenever $N\ge N_0$, two positive admissible sequences which differ by one
    at a strict nonterminal coordinate $k$ in the level-$N$ completion band, with
    $N<k$ and $k+1<N+d$, and which agree at every other coordinate below $N+d$, have
    level-$N$ finite all-ones weighted partial sums whose absolute difference is at most
    $\operatorname{weighted\_tail}(d,w,\beta,1,N)$. -/)
  (proof := /-- Unpack the strict nonterminal edge-control hypothesis from
    \cref{def:negative-strict-nonterminal-edge-control}. Its threshold and quantified
    assertion are exactly the asserted uniform bound for strict nonterminal adjacent
    endpoints at level $N$. -/)
  (title := /-- Strict nonterminal edge gap is below the lower tail -/)
  (latexEnv := "lemma")]
lemma negative_strict_nonterminal_edge_gap_le_tail
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (hstrict : negative_strict_nonterminal_edge_control d w beta gamma) :
    exists N0 : Nat,
      forall N : Nat, N0 <= N ->
        forall u v : Nat -> Nat,
          positive_nat_seq u ->
          positive_nat_seq v ->
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
          (exists k : Nat,
            N < k /\
            k + 1 < N + d /\
            ((u k + 1 = v k) \/ (v k + 1 = u k)) /\
            (forall n : Nat, n < N + d -> Not (n = k) -> u n = v n)) ->
            |(∑ n ∈ Finset.range (N + 1),
                (1 : Real) / weighted_window d w u n) -
              (∑ n ∈ Finset.range (N + 1),
                (1 : Real) / weighted_window d w v n)| <=
              weighted_tail d w beta (fun _ : Nat => 1) N := by
  exact hstrict

@[blueprint "lem:negative-strict-nonterminal-terminal-sweep-control"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have
    positive last weight, and let $\beta_n\le\gamma_n$ be admissible integer intervals
    whose lower weighted-window reciprocals are summable and whose negative-growth term
    tends to infinity. Assume in addition the strict nonterminal edge-control property of
    \cref{def:negative-strict-nonterminal-edge-control}. Then there is a level $N_0$
    such that, whenever $N\ge N_0$ and positive admissible sequences $u$ and $v$ differ
    by exactly one at some coordinate $k$ with $N<k$ and $k+1<N+d$, and agree at every
    other coordinate below $N+d$, there is a finite chain from $u$ to $v$ whose vertices
    are all positive and admissible. For each consecutive pair in the chain, either there
    is a coordinate $q$ with $N\le q$ and $q+1=N+d$ such that the pair differs by exactly
    one at $q$ and agrees at every other coordinate below $N+d$, or the two level-$N$
    finite left endpoints have absolute difference at most the level-$N$ all-ones lower
    tail $\operatorname{weighted\_tail}(d,w,\beta,1,N)$. -/)
  (proof := /-- Let $N_0$ be the threshold supplied by
    \cref{lem:negative-strict-nonterminal-edge-gap-le-tail}, using the strict
    nonterminal edge-control hypothesis. Fix $N\ge N_0$ and endpoints $u,v$ satisfying
    the displayed strict nonterminal adjacency condition. Take the chain of length one,
    with first vertex $u$ and last vertex $v$. The endpoint hypotheses give positivity
    and admissible bounds for both vertices. For the unique consecutive pair in this
    chain, the cited strict nonterminal estimate gives exactly the asserted level-$N$
    lower-tail bound for the two finite left endpoints. Hence the second alternative in
    the edge certificate holds, and no terminal-adjacent edge is needed. -/)
  (title := /-- Strict nonterminal transport edge control -/)
  (latexEnv := "lemma")]
lemma negative_strict_nonterminal_terminal_sweep_control
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (hstrict : negative_strict_nonterminal_edge_control d w beta gamma) :
    exists N0 : Nat,
      forall N : Nat, N0 <= N ->
        forall u v : Nat -> Nat,
          positive_nat_seq u ->
          positive_nat_seq v ->
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
          (exists k : Nat,
            N < k /\
            k + 1 < N + d /\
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
                  ((exists q : Nat,
                    N <= q /\
                    q + 1 = N + d /\
                    ((chain m q + 1 = chain (m + 1) q) \/
                      (chain (m + 1) q + 1 = chain m q)) /\
                    (forall n : Nat, n < N + d -> Not (n = q) ->
                      chain m n = chain (m + 1) n)) \/
                  |(∑ n ∈ Finset.range (N + 1),
                      (1 : Real) / weighted_window d w (chain m) n) -
                    (∑ n ∈ Finset.range (N + 1),
                      (1 : Real) / weighted_window d w (chain (m + 1)) n)| <=
                    weighted_tail d w beta (fun _ : Nat => 1) N) := by
  obtain ⟨N0, hN0⟩ :=
    negative_strict_nonterminal_edge_gap_le_tail hd hlast hadm hsum hcond hstrict
  refine ⟨N0, ?_⟩
  intro N hN u v hu hv hu_bounds hv_bounds huv
  let chain : Nat -> Nat -> Nat := fun m => if m = 0 then u else v
  refine ⟨1, chain, ?_, ?_, ?_, ?_⟩
  · simp [chain]
  · simp [chain]
  · intro m hm
    by_cases hzero : m = 0
    · simp [chain, hzero, hu, hu_bounds]
    · simp [chain, hzero, hv, hv_bounds]
  · intro m hm
    have hm_zero : m = 0 := by omega
    subst m
    right
    simpa [chain] using hN0 N hN u v hu hv hu_bounds hv_bounds huv

@[blueprint "lem:negative-strict-nonterminal-transport-gap-le-tail"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have
    positive last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible
    interval endpoints. Assume that the lower weighted-window reciprocal sequence is
    summable, that the negative-condition term tends to infinity, and that
    $\beta,\gamma$ satisfy the strict nonterminal edge-control property of
    \cref{def:negative-strict-nonterminal-edge-control}. Then there exists
    $N_0\in\mathbb N$ such that for every $N\ge N_0$ and every pair of positive integer
    sequences $u,v$ with $\beta_n\le u_n\le\gamma_n$ and
    $\beta_n\le v_n\le\gamma_n$ for all $n$, if there exists $k\in\mathbb N$ such that
    $N<k$, $k+1<N+d$, $u$ and $v$ differ by one at $k$, and $u_n=v_n$ for all
    $n<N+d$ with $n\ne k$, then there are $r\in\mathbb N$ and a chain
    $m\mapsto A_m$ from $u$ to $v$, indexed by $0\le m\le r$, whose vertices are
    positive and lie between $\beta$ and $\gamma$. Moreover, for every $m<r$,
    \[
      \left|\sum_{n=0}^{N}\frac{1}{\operatorname{weighted\_window}(d,w,A_m,n)}
      -\sum_{n=0}^{N}\frac{1}{\operatorname{weighted\_window}(d,w,A_{m+1},n)}\right|
      \le \operatorname{weighted\_tail}(d,w,\beta,1,N).
    \] -/)
  (proof := /-- Choose a threshold valid for
    \cref{lem:negative-strict-nonterminal-terminal-sweep-control} and for the terminal
    quantitative estimate. Fix $N$ above that threshold and endpoints $u,v$ satisfying
    the strict nonterminal adjacency condition. The terminal-sweep control lemma gives a
    finite positive admissible chain from $u$ to $v$ such that every consecutive pair is
    either terminal-adjacent at level $N$ or already has its level-$N$ finite
    left-endpoint gap bounded by the level-$N$ all-ones lower tail. In the second case
    the desired estimate is part of the certificate. In the terminal-adjacent case,
    \cref{lem:negative-terminal-partial-sum-gap-le-first-tail} bounds the level-$N$
    finite left-endpoint gap by the first shifted lower-window reciprocal, and
    \cref{lem:negative-lower-tail-first-term-le} compares that reciprocal with the
    level-$N$ all-ones lower tail. Thus each edge of the same chain satisfies the
    displayed gap bound, and the chain endpoints and vertex bounds are those supplied by
    the terminal-sweep control. -/)
  (title := /-- Strict nonterminal transport with quantitative gap control -/)
  (latexEnv := "lemma")]
lemma negative_strict_nonterminal_transport_gap_le_tail
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (hstrict : negative_strict_nonterminal_edge_control d w beta gamma) :
    exists N0 : Nat,
      forall N : Nat, N0 <= N ->
        forall u v : Nat -> Nat,
          positive_nat_seq u ->
          positive_nat_seq v ->
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
          (exists k : Nat,
            N < k /\
            k + 1 < N + d /\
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
                  |(∑ n ∈ Finset.range (N + 1),
                      (1 : Real) / weighted_window d w (chain m) n) -
                    (∑ n ∈ Finset.range (N + 1),
                      (1 : Real) / weighted_window d w (chain (m + 1)) n)| <=
                    weighted_tail d w beta (fun _ : Nat => 1) N := by
  classical
  let jlast : Fin d := ⟨d - 1, by omega⟩
  have hjlast : jlast.val + 1 = d := by
    dsimp [jlast]
    omega
  obtain ⟨Nsweep, hNsweep⟩ :=
    negative_strict_nonterminal_terminal_sweep_control hd hlast hadm hsum hcond hstrict
  have hlarge_eventually :
      ∀ᶠ N : ℕ in Filter.atTop,
        (w jlast : ℝ) ≤ negative_condition_term d w beta gamma N :=
    hcond.eventually_ge_atTop (w jlast : ℝ)
  rcases Filter.eventually_atTop.1 hlarge_eventually with ⟨Nlarge, hNlarge⟩
  refine ⟨max Nsweep Nlarge, ?_⟩
  intro N hN u v hu_pos hv_pos hu_bounds hv_bounds hadj
  have hN_sweep : Nsweep ≤ N := le_trans (Nat.le_max_left Nsweep Nlarge) hN
  have hN_large : Nlarge ≤ N := le_trans (Nat.le_max_right Nsweep Nlarge) hN
  rcases hNsweep N hN_sweep u v hu_pos hv_pos hu_bounds hv_bounds hadj with
    ⟨r, chain, hchain_start, hchain_end, hchain_vertices, hchain_edges⟩
  refine ⟨r, chain, hchain_start, hchain_end, hchain_vertices, ?_⟩
  intro m hm
  rcases hchain_edges m hm with hterminal | htail
  · have hchain_m := hchain_vertices m (le_of_lt hm)
    have hchain_m1 := hchain_vertices (m + 1) (Nat.succ_le_of_lt hm)
    have hgap_first :
        |(∑ n ∈ Finset.range (N + 1),
            (1 : Real) / weighted_window d w (chain m) n) -
          (∑ n ∈ Finset.range (N + 1),
            (1 : Real) / weighted_window d w (chain (m + 1)) n)| ≤
          (1 : Real) / weighted_window d w beta (N + 1) := by
      exact negative_terminal_partial_sum_gap_le_first_tail
        (d := d) (w := w) (beta := beta) (gamma := gamma)
        (u := chain m) (v := chain (m + 1)) (N := N) (jlast := jlast)
        hjlast hlast hadm (hNlarge N hN_large)
        hchain_m.1 hchain_m1.1 hchain_m.2 hchain_m1.2 hterminal
    have hfirst_tail :
        (1 : Real) / weighted_window d w beta (N + 1) ≤
          weighted_tail d w beta (fun _ : Nat => 1) N := by
      exact negative_lower_tail_first_term_le (d := d) (w := w) (beta := beta)
        hadm.1 hsum N
    exact hgap_first.trans hfirst_tail
  · exact htail

@[blueprint "lem:negative-nonterminal-transport-gap-le-tail"
  (statement := /-- Let $d\in\mathbb N$ with $0<d$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$ have positive last weight, and let
    $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible interval endpoints. Assume that
    the reciprocal lower weighted-window sequence
    $n\mapsto 1/\operatorname{weighted\_window}(d,w,\beta,n)$ is summable, that
    $\beta_n/\gamma_n\to 0$, that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to\infty$, and that
    the strict nonterminal edge-control predicate holds for $(d,w,\beta,\gamma)$. Then
    there exists $N_0\in\mathbb N$ such that for every $N\ge N_0$ and every pair of
    positive integer sequences $u,v$ satisfying
    $\beta_n\le u_n\le\gamma_n$ and $\beta_n\le v_n\le\gamma_n$ for all $n$, if there
    exists $k\in\mathbb N$ with $N<k$, $k+1<N+d$, $u$ and $v$ differing by one at $k$,
    and $u_n=v_n$ for all $n<N+d$ with $n\ne k$, then $u$ and $v$ can be joined by a
    finite chain of positive sequences satisfying the same interval bounds. The chain
    starts at $u$, ends at $v$, and for every consecutive pair in the chain the absolute
    difference of the two level-$N$ finite left endpoints is at most the level-$N$
    all-ones lower tail $\operatorname{weighted\_tail}(d,w,\beta,1,N)$. -/)
  (proof := /-- Apply
    \cref{lem:negative-strict-nonterminal-transport-gap-le-tail} with the present
    admissibility, summability, last-weight, negative-growth, and strict nonterminal
    edge-control hypotheses. That lemma does not require the separation hypothesis, and
    its conclusion is exactly the stated finite chain from $u$ to $v$ with the level-$N$
    all-ones lower-tail bound on every consecutive pair of level-$N$ finite left
    endpoints. -/)
  (title := /-- Quantitative nonterminal transport gap bound -/)
  (latexEnv := "lemma")]
lemma negative_nonterminal_transport_gap_le_tail
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (hstrict : negative_strict_nonterminal_edge_control d w beta gamma) :
    exists N0 : Nat,
      forall N : Nat, N0 <= N ->
        forall u v : Nat -> Nat,
          positive_nat_seq u ->
          positive_nat_seq v ->
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
          (exists k : Nat,
            N < k /\
            k + 1 < N + d /\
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
                  |(∑ n ∈ Finset.range (N + 1),
                      (1 : Real) / weighted_window d w (chain m) n) -
                    (∑ n ∈ Finset.range (N + 1),
                      (1 : Real) / weighted_window d w (chain (m + 1)) n)| <=
                    weighted_tail d w beta (fun _ : Nat => 1) N := by
  exact negative_strict_nonterminal_transport_gap_le_tail
    (d := d) (w := w) (beta := beta) (gamma := gamma)
    hd hlast hadm hsum hcond hstrict

@[blueprint "lem:negative-nonterminal-transport-overlap-bridge"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible interval
    endpoints. Assume that the reciprocal lower weighted-window sequence is summable,
    that $\beta_n/\gamma_n\to0$, that the negative condition term tends to infinity, and
    that strict nonterminal edge control holds for $(d,w,\beta,\gamma)$. Then there is
    $N_0\in\mathbb N$ such that, for every $N\ge N_0$ and every positive admissible
    pair $u,v:\mathbb N\to\mathbb N$, if $u$ and $v$ differ by one at some coordinate
    $k$ with $N<k$ and $k+1<N+d$, and agree at every other coordinate below $N+d$, then
    there is a finite chain from $u$ to $v$ of positive admissible sequences whose
    consecutive level-$N$ negative completion intervals have a common point. -/)
  (proof := /-- Choose the threshold supplied by
    \cref{lem:negative-nonterminal-transport-gap-le-tail}. Fix $N$ above that threshold
    and two endpoints satisfying the stated nonterminal adjacency condition. The cited
    quantitative transport lemma gives a finite admissible chain from $u$ to $v$ such
    that every consecutive pair has level-$N$ finite left endpoints whose absolute
    difference is bounded by the level-$N$ all-ones lower tail. Unfolding
    \cref{def:weighted-tail} and \cref{def:weighted-window}, admissibility gives a
    positive lower weighted-window denominator at every index, so every all-ones lower
    tail summand is non-negative and the tail is non-negative. By
    \cref{def:negative-completion-interval}, the two level-$N$ completion intervals
    attached to a consecutive pair are closed intervals with this common tail as their
    length. Applying \cref{lem:negative-icc-overlap-of-abs-sub-le} to each consecutive
    pair therefore gives a common point of the corresponding completion intervals.
    Keeping the same finite chain gives the asserted overlap chain from $u$ to $v$. -/)
  (title := /-- Bridge from nonterminal transport to overlap chains -/)
  (latexEnv := "lemma")]
lemma negative_nonterminal_transport_overlap_bridge
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (hstrict : negative_strict_nonterminal_edge_control d w beta gamma) :
    exists N0 : Nat,
      forall N : Nat, N0 <= N ->
        forall u v : Nat -> Nat,
          positive_nat_seq u ->
          positive_nat_seq v ->
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
          (exists k : Nat,
            N < k /\
            k + 1 < N + d /\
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
  classical
  rcases negative_nonterminal_transport_gap_le_tail
      (d := d) (w := w) (beta := beta) (gamma := gamma)
      hd hlast hadm hsum hsep hcond hstrict with ⟨N0, hN0⟩
  refine ⟨N0, ?_⟩
  intro N hN u v hu_pos hv_pos hu_bounds hv_bounds hadj
  rcases hN0 N hN u v hu_pos hv_pos hu_bounds hv_bounds hadj with
    ⟨r, chain, hchain_zero, hchain_r, hchain_adm, hgap⟩
  refine ⟨r, chain, hchain_zero, hchain_r, hchain_adm, ?_⟩
  intro m hm
  let Su : ℝ := ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w (chain m) n
  let Sv : ℝ := ∑ n ∈ Finset.range (N + 1),
    (1 : ℝ) / weighted_window d w (chain (m + 1)) n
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
    exact tsum_nonneg (fun q : ℕ => by
      exact div_nonneg (by norm_num) (le_of_lt (hwin_beta_pos (N + 1 + q))))
  have hgap_tail : |Su - Sv| ≤ T := by
    dsimp [Su, Sv, T]
    exact hgap m hm
  have hoverlap := negative_icc_overlap_of_abs_sub_le (L1 := Su) (L2 := Sv) (T := T)
    htail_nonneg hgap_tail
  simpa [negative_completion_interval, Su, Sv, T] using hoverlap

@[blueprint "def:negative-strict-nonterminal-chain-cover"
  (statement := /-- For fixed interval data $\beta_n\le\gamma_n$, this predicate records
    the overlap-chain hypothesis needed for strict nonterminal one-coordinate moves in a
    level-$N$ completion band. It asserts that, after some threshold $N_0$, any two
    positive admissible endpoints which differ by one at a coordinate $k$ satisfying
    $N\le k$ and $k+1<N+d$, and which agree at every other coordinate below $N+d$, can
    be joined by a finite chain of positive admissible sequences whose consecutive
    level-$N$ negative completion intervals intersect. -/)
  (title := /-- Strict nonterminal completion-band chain cover -/)
  (latexEnv := "definition")]
def negative_strict_nonterminal_chain_cover
    (d : Nat) (w : Fin d -> Nat) (beta gamma : Nat -> Nat) : Prop :=
  exists N0 : Nat,
    forall N : Nat, N0 <= N ->
      forall u v : Nat -> Nat,
        positive_nat_seq u ->
        positive_nat_seq v ->
        (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
        (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
        (exists k : Nat,
          N <= k /\
          k + 1 < N + d /\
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
                  (negative_completion_interval d w beta gamma N (chain (m + 1))) t

@[blueprint "thm:negative-strict-nonterminal-chain-cover-from-edge-control"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible interval
    endpoints. Assume that the reciprocal lower weighted-window sequence is summable,
    that $\beta_n/\gamma_n\to0$, that the negative condition term tends to infinity, and
    that strict nonterminal edge control holds for $(d,w,\beta,\gamma)$. Then there is
    $N_0\in\mathbb N$ such that, for every $N\ge N_0$ and every positive sequence
    $u,v:\mathbb N\to\mathbb N$ with $\beta_n\le u_n\le\gamma_n$ and
    $\beta_n\le v_n\le\gamma_n$ for every $n$, if there is a coordinate $k$ with
    $N<k$, $k+1<N+d$, either $u_k+1=v_k$ or $v_k+1=u_k$, and $u_n=v_n$ for every
    $n<N+d$ with $n\ne k$, then $u$ and $v$ are joined by a finite chain of positive
    sequences satisfying the same coordinatewise bounds, whose consecutive level-$N$
    negative completion intervals have a common point. -/)
  (proof := /-- Apply \cref{lem:negative-nonterminal-transport-overlap-bridge}. Its
    hypotheses are precisely the present admissibility, summability, separation,
    negative-growth, last-weight, and right-interior edge-control hypotheses, and its
    conclusion is exactly the asserted finite overlap chain for each coordinate with
    $N<k$ and $k+1<N+d$. -/)
  (title := /-- Right-interior strict nonterminal chain cover from edge control -/)
  (latexEnv := "theorem")]
theorem negative_strict_nonterminal_chain_cover_from_edge_control
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (hstrict : negative_strict_nonterminal_edge_control d w beta gamma) :
    exists N0 : Nat,
      forall N : Nat, N0 <= N ->
        forall u v : Nat -> Nat,
          positive_nat_seq u ->
          positive_nat_seq v ->
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
          (exists k : Nat,
            N < k /\
            k + 1 < N + d /\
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
  exact negative_nonterminal_transport_overlap_bridge
    (d := d) (w := w) (beta := beta) (gamma := gamma)
    hd hlast hadm hsum hsep hcond hstrict

@[blueprint "lem:negative-strict-nonterminal-chain-cover-length-one"
  (statement := /-- For every weight function $w:\operatorname{Fin}(1)\to\mathbb N$
    and every pair of functions $\beta,\gamma:\mathbb N\to\mathbb N$, the strict
    nonterminal chain-cover predicate of
    \cref{def:negative-strict-nonterminal-chain-cover} holds with window length $1$. -/)
  (proof := /-- In the case $d=1$, there is no natural number $k$ satisfying both
    $N\le k$ and $k+1<N+1$. Thus the adjacency hypothesis in
    \cref{def:negative-strict-nonterminal-chain-cover} is empty at every level, and the
    quantified implication in that definition is vacuous. -/)
  (title := /-- Length-one strict nonterminal cover -/)
  (latexEnv := "lemma")]
lemma negative_strict_nonterminal_chain_cover_length_one
    {w : Fin 1 -> Nat} {beta gamma : Nat -> Nat} :
    negative_strict_nonterminal_chain_cover 1 w beta gamma := by
  refine ⟨0, ?_⟩
  intro N _ _ _ _ _ _ _ hadj
  rcases hadj with ⟨k, hkN, hklt, _⟩
  omega

@[blueprint "lem:negative-nonterminal-transport-overlap-chain"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible interval
    data. Assume that $\sum_n(\operatorname{weighted\_window}(d,w,\beta,n))^{-1}$
    is summable, that $\beta_n/\gamma_n\to0$, that the negative-condition term tends to
    infinity, and that the strict nonterminal chain-cover property holds for
    $(d,w,\beta,\gamma)$. Then there is a level $N_0$ such that, for every $N\ge N_0$
    and every pair of positive sequences $u,v:\mathbb N\to\mathbb N$ satisfying
    $\beta_n\le u_n\le\gamma_n$ and $\beta_n\le v_n\le\gamma_n$ for all $n$, if there is
    an index $k$ with $N\le k$, $k+1<N+d$, $u_k+1=v_k$ or $v_k+1=u_k$, and
    $u_n=v_n$ for every $n<N+d$ with $n\ne k$, then there are a natural number $r$ and a
    chain $c:\mathbb N\to\mathbb N\to\mathbb N$ such that $c_0=u$ and $c_r=v$, every
    $c_m$ with $m\le r$ is positive and lies between $\beta$ and $\gamma$ coordinatewise,
    and every consecutive pair $c_m,c_{m+1}$ with $m<r$ has intersecting level-$N$
    negative completion intervals. -/)
  (proof := /-- The hypothesis that the strict nonterminal chain-cover property holds for
    $(d,w,\beta,\gamma)$ is, by \cref{def:negative-strict-nonterminal-chain-cover},
    exactly the asserted existence of a threshold $N_0$ and the corresponding finite
    overlap chain for every admissible strict nonterminal adjacent pair. Therefore this
    hypothesis directly proves the conclusion. -/)
  (title := /-- Nonterminal transport produces overlapping completion chains -/)
  (latexEnv := "lemma")]
lemma negative_nonterminal_transport_overlap_chain
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (hstrict_chain : negative_strict_nonterminal_chain_cover d w beta gamma) :
    exists N0 : Nat,
      forall N : Nat, N0 <= N ->
        forall u v : Nat -> Nat,
          positive_nat_seq u ->
          positive_nat_seq v ->
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
          (exists k : Nat,
            N <= k /\
            k + 1 < N + d /\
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
  exact hstrict_chain

@[blueprint "lem:negative-nonterminal-full-prefix-adjacent-chain"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be interval-admissible.
    Assume that $\sum_n (\operatorname{weighted\_window}(d,w,\beta,n))^{-1}$ is
    summable, that $\beta_n/\gamma_n\to0$, that the negative-condition term tends to
    infinity, and that the strict nonterminal chain-cover property holds for
    $(d,w,\beta,\gamma)$. Then there is a level $N_0$ such that, for every $N\ge N_0$
    and every pair of positive sequences $u,v:\mathbb N\to\mathbb N$ with
    $\beta_n\le u_n\le\gamma_n$ and $\beta_n\le v_n\le\gamma_n$ for all $n$, if there is
    an index $k$ with $N\le k$, $k+1<N+d$, $u_k+1=v_k$ or $v_k+1=u_k$, and
    $u_n=v_n$ for every $n<N+d$ with $n\ne k$, then there are a natural number $r$ and a
    chain $c:\mathbb N\to\mathbb N\to\mathbb N$ such that $c_0=u$ and $c_r=v$, each
    $c_m$ with $m\le r$ is positive and lies between $\beta$ and $\gamma$
    coordinatewise, and every consecutive pair $c_m,c_{m+1}$ with $m<r$ has
    intersecting level-$N$ negative completion intervals. -/)
  (proof := /-- Apply \cref{lem:negative-nonterminal-transport-overlap-chain}. Its
    hypotheses are exactly the present hypotheses on $d$, $w$, $\beta$, $\gamma$, the
    summability, separation, negative-growth, and strict nonterminal chain-cover
    assumptions, and its conclusion is precisely the asserted finite chain for every
    one-coordinate adjacent pair whose changed coordinate is in the completion band and is
    nonterminal. -/)
  (title := /-- Nonterminal full-prefix adjacent moves admit overlapping chains -/)
  (latexEnv := "lemma")]
lemma negative_nonterminal_full_prefix_adjacent_chain
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (hstrict_chain : negative_strict_nonterminal_chain_cover d w beta gamma) :
    exists N0 : Nat,
      forall N : Nat, N0 <= N ->
        forall u v : Nat -> Nat,
          positive_nat_seq u ->
          positive_nat_seq v ->
          (forall n : Nat, beta n <= u n /\ u n <= gamma n) ->
          (forall n : Nat, beta n <= v n /\ v n <= gamma n) ->
          (exists k : Nat,
            N <= k /\
            k + 1 < N + d /\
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
  exact negative_nonterminal_transport_overlap_chain hd hlast hadm hsum hsep hcond hstrict_chain

@[blueprint "def:negative-early-prefix-transport-cover"
  (statement := /-- For fixed interval data $\beta_n\le\gamma_n$, this predicate records
    the explicit compensation hypothesis needed to cross one-coordinate adjacent moves
    whose changed coordinate lies strictly before the level-$N$ completion band. It
    asserts that, after some threshold $N_0$, every positive admissible adjacent pair
    which agrees below $N+d$ away from the changed coordinate is connected by a finite
    chain of positive admissible sequences, and every consecutive pair of level-$N$
    negative completion intervals in that chain intersects. -/)
  (title := /-- Early prefix transport cover for negative completions -/)
  (latexEnv := "definition")]
def negative_early_prefix_transport_cover
    (d : Nat) (w : Fin d -> Nat) (beta gamma : Nat -> Nat) : Prop :=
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
                  (negative_completion_interval d w beta gamma N (chain (m + 1))) t

@[blueprint "def:negative-early-prefix-chain-cover"
  (statement := /-- For fixed interval data $\beta_n\le\gamma_n$, this predicate records
    the additional coverage needed to cross nonterminal one-coordinate adjacent moves in
    the full prefix grid below $N+d$. It is the conjunction of the explicit early-prefix
    transport cover from \cref{def:negative-early-prefix-transport-cover} and the strict
    completion-band chain-cover property of
    \cref{def:negative-strict-nonterminal-chain-cover}. -/)
  (title := /-- Nonterminal prefix chain cover for negative completions -/)
  (latexEnv := "definition")]
def negative_early_prefix_chain_cover
    (d : Nat) (w : Fin d -> Nat) (beta gamma : Nat -> Nat) : Prop :=
  negative_early_prefix_transport_cover d w beta gamma /\
  negative_strict_nonterminal_chain_cover d w beta gamma

@[blueprint "lem:negative-early-prefix-transport-overlap-chain"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ satisfy
    \cref{def:interval-admissible}. Assume that
    $\operatorname{weighted\_window}(d,w,\beta,n)^{-1}$ is summable in $n$, that
    $\beta_n/\gamma_n\to0$, that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to\infty$, that
    \cref{def:negative-early-prefix-transport-cover} holds, and that
    \cref{def:negative-strict-nonterminal-chain-cover} holds. Then there is $N_0$ such
    that, for every $N\ge N_0$ and every pair of positive sequences
    $u,v:\mathbb N\to\mathbb N$ satisfying $\beta_n\le u_n\le\gamma_n$ and
    $\beta_n\le v_n\le\gamma_n$ for all $n$, if there is $k<N$ with $u_k+1=v_k$ or
    $v_k+1=u_k$, and with $u_n=v_n$ for every $n<N+d$ with $n\ne k$, then there are
    $r\in\mathbb N$ and a chain $c:\mathbb N\to(\mathbb N\to\mathbb N)$ such that
    $c_0=u$, $c_r=v$, every $c_m$ with $m\le r$ is positive and bounded by $\beta$ and
    $\gamma$, and for every $m<r$ the level-$N$ negative completion intervals of $c_m$
    and $c_{m+1}$ have a common real point. -/)
  (proof := /-- The early-prefix transport-cover hypothesis is exactly the quantified
    assertion in \cref{def:negative-early-prefix-transport-cover}. Its threshold applies
    to every sufficiently large level $N$ and to every positive admissible adjacent pair
    below that level which agrees below $N+d$ away from the changed coordinate. Unpacking
    this hypothesis gives the required finite admissible chain from $u$ to $v$ with an
    intersection point for every consecutive pair of level-$N$ negative completion
    intervals. -/)
  (title := /-- Early prefix transport produces overlap chains -/)
  (latexEnv := "lemma")]
lemma negative_early_prefix_transport_overlap_chain
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (htransport : negative_early_prefix_transport_cover d w beta gamma)
    (hstrict_chain : negative_strict_nonterminal_chain_cover d w beta gamma) :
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
  exact htransport

@[blueprint "thm:negative-early-prefix-chain-cover-from-growth"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ satisfy
    \cref{def:interval-admissible}. Assume that
    $n\mapsto\operatorname{weighted\_window}(d,w,\beta,n)^{-1}$ is summable, that
    $\beta_n/\gamma_n\to0$, and that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to\infty$. If the
    explicit early-prefix transport-cover property of
    \cref{def:negative-early-prefix-transport-cover} and the strict nonterminal
    chain-cover property of \cref{def:negative-strict-nonterminal-chain-cover} both hold,
    then the combined nonterminal prefix chain-cover property of
    \cref{def:negative-early-prefix-chain-cover} holds. -/)
  (proof := /-- By \cref{lem:negative-early-prefix-transport-overlap-chain}, the
    explicit early-prefix transport-cover hypothesis gives the first conjunct of the
    combined cover, namely the early-prefix transport-cover property of
    \cref{def:negative-early-prefix-transport-cover}. By
    \cref{def:negative-early-prefix-chain-cover}, the required combined nonterminal
    prefix chain-cover property is the conjunction of this transport-cover property and
    the strict nonterminal chain-cover property of
    \cref{def:negative-strict-nonterminal-chain-cover}. Pairing the result of
    \cref{lem:negative-early-prefix-transport-overlap-chain} with the supplied strict
    nonterminal chain-cover hypothesis gives the required combined cover. -/)
  (title := /-- Prefix chain cover from explicit transport and strict cover -/)
  (latexEnv := "theorem")]
theorem negative_early_prefix_chain_cover_from_growth
    {d : Nat} {w : Fin d -> Nat} {beta gamma : Nat -> Nat}
    (hd : 0 < d)
    (hlast : last_weight_positive d w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : Nat => Inv.inv (weighted_window d w beta n)))
    (hsep : Filter.Tendsto
      (fun n : Nat => (beta n : Real) / (gamma n : Real)) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (htransport : negative_early_prefix_transport_cover d w beta gamma)
    (hstrict_chain : negative_strict_nonterminal_chain_cover d w beta gamma) :
    negative_early_prefix_chain_cover d w beta gamma := by
  exact ⟨negative_early_prefix_transport_overlap_chain hd hlast hadm hsum hsep hcond htransport hstrict_chain,
    hstrict_chain⟩

@[blueprint "lem:negative-full-prefix-adjacent-bridge"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be interval-admissible.
    Assume that $\sum_n \operatorname{weighted\_window}(d,w,\beta,n)^{-1}$ is summable,
    that $\beta_n/\gamma_n\to0$, that the negative-condition term tends to infinity,
    and that \cref{def:negative-early-prefix-chain-cover} holds. Then there is a level
    $N_0$ such that, for every $N\ge N_0$ and every pair of positive sequences
    $u,v:\mathbb N\to\mathbb N$ satisfying $\beta_n\le u_n\le\gamma_n$ and
    $\beta_n\le v_n\le\gamma_n$ for all $n$, if there is a coordinate $k<N+d$ such
    that $u_k+1=v_k$ or $v_k+1=u_k$, and if $u_n=v_n$ for every $n<N+d$ with
    $n\ne k$, then there are $r\in\mathbb N$ and a chain
    $c:\mathbb N\to(\mathbb N\to\mathbb N)$ with $c_0=u$ and $c_r=v$, every $c_m$ for
    $m\le r$ is positive and lies between $\beta$ and $\gamma$ coordinatewise, and the
    level-$N$ negative completion intervals attached to $c_m$ and $c_{m+1}$ intersect
    for every $m<r$. -/)
  (proof := /-- Take a common threshold for the early-prefix component of
    \cref{def:negative-early-prefix-chain-cover}, for
    \cref{lem:negative-adjacent-grid-completion-overlap}, and for
    \cref{lem:negative-nonterminal-full-prefix-adjacent-chain}. Fix $N$ above this
    threshold and suppose that $u$ and $v$ differ by one in a single coordinate
    $k<N+d$. If $k<N$, the early-prefix cover gives the asserted finite overlapping
    chain. If $N\le k$ and $k+1=N+d$, then the adjacency is terminal. Applying
    \cref{lem:negative-adjacent-grid-completion-overlap} gives a point common to the two
    level-$N$ intervals in \cref{def:negative-completion-interval}; the two-term chain
    $(u,v)$ therefore has all required vertex bounds and the required consecutive
    overlap. If $N\le k$ and $k+1<N+d$, then the adjacency is nonterminal inside the
    completion band. The second component of
    \cref{def:negative-early-prefix-chain-cover} supplies the strict nonterminal
    chain-cover hypothesis, and \cref{lem:negative-nonterminal-full-prefix-adjacent-chain}
    supplies exactly the finite positive bounded chain from $u$ to $v$ whose consecutive
    level-$N$ negative completion intervals intersect. These alternatives exhaust all
    possibilities because $k<N+d$. -/)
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
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (hearly : negative_early_prefix_chain_cover d w beta gamma) :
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
  classical
  rcases hearly with ⟨hearly_transport, hstrict_chain⟩
  rcases hearly_transport with ⟨Nearly, hNearly⟩
  rcases negative_adjacent_grid_completion_overlap
      (d := d) (w := w) (beta := beta) (gamma := gamma)
      hd hlast hadm hsum hsep hcond with ⟨Nterminal, hNterminal⟩
  rcases negative_nonterminal_full_prefix_adjacent_chain
      (d := d) (w := w) (beta := beta) (gamma := gamma)
      hd hlast hadm hsum hsep hcond hstrict_chain with ⟨Nnonterminal, hNnonterminal⟩
  refine ⟨Nearly + Nterminal + Nnonterminal, ?_⟩
  intro N hN u v hu_pos hv_pos hu_bounds hv_bounds hadj
  have hN_early : Nearly <= N := by omega
  have hN_terminal : Nterminal <= N := by omega
  have hN_nonterminal : Nnonterminal <= N := by omega
  rcases hadj with ⟨k, hklt, hadj_k, hagree⟩
  by_cases hk_early : k < N
  · exact hNearly N hN_early u v hu_pos hv_pos hu_bounds hv_bounds
      ⟨k, hk_early, hadj_k, hagree⟩
  · have hk_ge : N <= k := Nat.le_of_not_gt hk_early
    by_cases hk_terminal : k + 1 = N + d
    · rcases hNterminal N hN_terminal u v hu_pos hv_pos hu_bounds hv_bounds
          ⟨k, hk_ge, hk_terminal, hadj_k, hagree⟩ with ⟨t, ht⟩
      let chain : Nat -> Nat -> Nat := fun m => if m = 0 then u else v
      refine ⟨1, chain, ?_, ?_, ?_, ?_⟩
      · simp [chain]
      · simp [chain]
      · intro m hm
        by_cases hm0 : m = 0
        · subst m
          constructor
          · simpa [chain] using hu_pos
          · intro n
            simpa [chain] using hu_bounds n
        · have hchain : chain m = v := by
            simp [chain, hm0]
          constructor
          · simpa [hchain] using hv_pos
          · intro n
            simpa [hchain] using hv_bounds n
      · intro m hm
        have hm0 : m = 0 := by omega
        subst m
        refine ⟨t, ?_⟩
        simpa [chain] using ht
    · have hk_nonterminal : k + 1 < N + d := by omega
      exact hNnonterminal N hN_nonterminal u v hu_pos hv_pos hu_bounds hv_bounds
        ⟨k, hk_ge, hk_nonterminal, hadj_k, hagree⟩

@[blueprint "lem:negative-full-prefix-endpoint-span-lower-bound"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be interval-admissible.
    Assume that $\sum_{n\ge0}(\prod_{j<d}\beta_{n+j}^{w_j})^{-1}$ is summable, that
    $\beta_n/\gamma_n\to0$, and that the negative-condition term tends to infinity.
    Then there are $\rho>0$ and $N_0$ such that, for every $N\ge N_0$, there exist
    positive integer sequences $u,v$ with $\beta_n\le u_n\le\gamma_n$ and
    $\beta_n\le v_n\le\gamma_n$ for every $n$, with $u_n=v_n=\beta_n$ for every
    $n\ge N+d$, and satisfying
    \[
      \sum_{n=0}^{N}\frac{1}{\prod_{j<d}u_{n+j}^{w_j}}+\rho
      \le
      \sum_{n=0}^{N}\frac{1}{\prod_{j<d}v_{n+j}^{w_j}}
      + \sum_{m=0}^{\infty}\frac{1}{\prod_{j<d}\beta_{N+1+m+j}^{w_j}}.
    \] -/)
  (proof := /-- By \cref{def:interval-admissible}, the sequences $\beta$ and $\gamma$
    are positive and satisfy $\beta_n\le\gamma_n$ for every $n$. Since
    $\beta_n/\gamma_n\to0$, choose $q$ large enough that $\beta_q/\gamma_q<1$, and also
    $q\ge d-1$. Let $j_*$ be the last element of $\operatorname{Fin}(d)$. By
    \cref{def:last-weight-positive}, $w_{j_*}>0$. With $N_0=q-(d-1)$, the terminal
    coordinate of the level-$N_0$ window is $q$, so \cref{def:weighted-window} gives a
    strict inequality between the $\beta$-window and the $\gamma$-window at $N_0$. Let
    $\rho$ be half of the corresponding strict reciprocal gap.

    For any $N\ge N_0$, define $u_n=\gamma_n$ for $n<N+d$ and $u_n=\beta_n$ for
    $n\ge N+d$, and define $v=\beta$. The positivity and pointwise bounds for $u$ and
    $v$ follow again from \cref{def:interval-admissible}. Every window in the partial
    sum through level $N$ for $u$ lies below coordinate $N+d$, hence equals the
    corresponding $\gamma$-window by \cref{def:weighted-window}. The reciprocal
    $\gamma$-summands are termwise at most the reciprocal $\beta$-summands, and the
    summand at $N_0$ contains the gap $2\rho$. Summing over $0\le n\le N$ gives the
    partial-sum inequality without the tail term; the tail term is non-negative after
    expanding \cref{def:weighted-tail}. This proves the asserted endpoint-span
    inequality. -/)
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
  classical
  let jlast : Fin d := ⟨d - 1, by omega⟩
  have hjlast : jlast.val + 1 = d := by
    dsimp [jlast]
    omega
  have hbeta_pos : positive_nat_seq beta := hadm.1
  have hgamma_pos : positive_nat_seq gamma := hadm.2.1
  have hbounds : ∀ n : ℕ, beta n ≤ gamma n := hadm.2.2.2.2
  have hwin_beta_pos : ∀ n : ℕ, 0 < weighted_window d w beta n := by
    intro n
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    exact pow_pos (by exact_mod_cast hbeta_pos (n + j.val)) (w j)
  have hwin_gamma_pos : ∀ n : ℕ, 0 < weighted_window d w gamma n := by
    intro n
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    exact pow_pos (by exact_mod_cast hgamma_pos (n + j.val)) (w j)
  have hwin_le : ∀ n : ℕ, weighted_window d w beta n ≤ weighted_window d w gamma n := by
    intro n
    unfold weighted_window
    refine Finset.prod_le_prod ?_ ?_
    · intro j hj
      exact pow_nonneg (by positivity) (w j)
    · intro j hj
      have hbase : (beta (n + j.val) : ℝ) ≤ (gamma (n + j.val) : ℝ) := by
        exact_mod_cast hbounds (n + j.val)
      exact pow_le_pow_left₀ (by positivity) hbase (w j)
  have hterm_le : ∀ n : ℕ,
      (1 : ℝ) / weighted_window d w gamma n ≤
        (1 : ℝ) / weighted_window d w beta n := by
    intro n
    exact div_le_div_of_nonneg_left (by norm_num) (hwin_beta_pos n) (hwin_le n)
  have hratio_eventually :
      ∀ᶠ n : ℕ in Filter.atTop,
        (beta n : ℝ) / (gamma n : ℝ) ≤ (1 / 2 : ℝ) := by
    exact hsep.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < (1 / 2 : ℝ)))
  rcases Filter.eventually_atTop.1 hratio_eventually with ⟨K, hK⟩
  let q : ℕ := max K (d - 1)
  have hKq : K ≤ q := by
    dsimp [q]
    exact le_max_left K (d - 1)
  have hq_ge : d - 1 ≤ q := by
    dsimp [q]
    exact le_max_right K (d - 1)
  have hratio_q : (beta q : ℝ) / (gamma q : ℝ) ≤ (1 / 2 : ℝ) := hK q hKq
  have hratio_q_lt_one : (beta q : ℝ) / (gamma q : ℝ) < 1 := by
    linarith
  have hgamma_q_pos : 0 < (gamma q : ℝ) := by
    exact_mod_cast hgamma_pos q
  have hbeta_q_lt_gamma_q_real : (beta q : ℝ) < (gamma q : ℝ) := by
    rw [div_lt_iff₀ hgamma_q_pos] at hratio_q_lt_one
    nlinarith
  let n0 : ℕ := q - (d - 1)
  have hn0_jlast : n0 + jlast.val = q := by
    dsimp [n0, jlast]
    omega
  have hlast_pos : 1 ≤ w jlast := hlast jlast hjlast
  have hlast_ne : w jlast ≠ 0 := by
    omega
  have hwin_strict : weighted_window d w beta n0 < weighted_window d w gamma n0 := by
    unfold weighted_window
    refine Finset.prod_lt_prod ?_ ?_ ?_
    · intro j hj
      exact pow_pos (by exact_mod_cast hbeta_pos (n0 + j.val)) (w j)
    · intro j hj
      have hbase : (beta (n0 + j.val) : ℝ) ≤ (gamma (n0 + j.val) : ℝ) := by
        exact_mod_cast hbounds (n0 + j.val)
      exact pow_le_pow_left₀ (by positivity) hbase (w j)
    · refine ⟨jlast, Finset.mem_univ jlast, ?_⟩
      have hbase_strict : (beta (n0 + jlast.val) : ℝ) <
          (gamma (n0 + jlast.val) : ℝ) := by
        simpa [hn0_jlast] using hbeta_q_lt_gamma_q_real
      exact pow_lt_pow_left₀ hbase_strict (by positivity) hlast_ne
  have hterm_strict :
      (1 : ℝ) / weighted_window d w gamma n0 <
        (1 : ℝ) / weighted_window d w beta n0 := by
    exact div_lt_div_of_pos_left (by norm_num) (hwin_beta_pos n0) hwin_strict
  let rho : ℝ :=
    ((1 : ℝ) / weighted_window d w beta n0 -
      (1 : ℝ) / weighted_window d w gamma n0) / 2
  have hrho_pos : 0 < rho := by
    dsimp [rho]
    linarith
  refine ⟨rho, hrho_pos, n0, ?_⟩
  intro N hN
  let u : ℕ → ℕ := fun n => if n < N + d then gamma n else beta n
  let v : ℕ → ℕ := beta
  have hu_pos : positive_nat_seq u := by
    intro n
    dsimp [u]
    split_ifs
    · exact hgamma_pos n
    · exact hbeta_pos n
  have hv_pos : positive_nat_seq v := by
    intro n
    exact hbeta_pos n
  have hu_bounds : ∀ n : ℕ, beta n ≤ u n ∧ u n ≤ gamma n := by
    intro n
    dsimp [u]
    by_cases hn : n < N + d
    · simp [hn, hbounds n]
    · simp [hn, hbounds n]
  have hv_bounds : ∀ n : ℕ, beta n ≤ v n ∧ v n ≤ gamma n := by
    intro n
    exact ⟨le_rfl, hbounds n⟩
  have hu_tail : ∀ n : ℕ, N + d ≤ n → u n = beta n := by
    intro n hn
    dsimp [u]
    simp [not_lt.mpr hn]
  have hv_tail : ∀ n : ℕ, N + d ≤ n → v n = beta n := by
    intro n hn
    rfl
  have hu_window_eq : ∀ n : ℕ, n ≤ N →
      weighted_window d w u n = weighted_window d w gamma n := by
    intro n hn
    unfold weighted_window
    apply Finset.prod_congr rfl
    intro j hj
    have hidx : n + j.val < N + d := by
      have hjlt : j.val < d := j.isLt
      omega
    simp [u, hidx]
  let diff : ℕ → ℝ := fun n =>
    (1 : ℝ) / weighted_window d w beta n -
      (1 : ℝ) / weighted_window d w gamma n
  have hdiff_nonneg : ∀ n : ℕ, 0 ≤ diff n := by
    intro n
    dsimp [diff]
    linarith [hterm_le n]
  have hrho_le_diff_n0 : rho ≤ diff n0 := by
    dsimp [rho, diff]
    linarith
  have hn0_mem : n0 ∈ Finset.range (N + 1) := by
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hN)
  have hdiff_n0_le_sum :
      diff n0 ≤ ∑ n ∈ Finset.range (N + 1), diff n := by
    exact Finset.single_le_sum (fun n hn => hdiff_nonneg n) hn0_mem
  have hrho_le_sum_diff : rho ≤ ∑ n ∈ Finset.range (N + 1), diff n :=
    le_trans hrho_le_diff_n0 hdiff_n0_le_sum
  have hsum_decomp :
      (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w beta n) =
        (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w gamma n) +
          (∑ n ∈ Finset.range (N + 1), diff n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    dsimp [diff]
    ring
  have hsum_gamma_rho_le_beta :
      (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w gamma n) + rho ≤
        (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w beta n) := by
    calc
      (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w gamma n) + rho
          ≤ (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w gamma n) +
              (∑ n ∈ Finset.range (N + 1), diff n) := by
            linarith
      _ = (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w beta n) := by
            rw [← hsum_decomp]
  have htail_nonneg : 0 ≤ weighted_tail d w beta (fun _ : ℕ => 1) N := by
    rw [weighted_tail]
    exact tsum_nonneg (fun m : ℕ => by
      exact div_nonneg (by norm_num) (le_of_lt (hwin_beta_pos (N + 1 + m))))
  have hsum_u_eq :
      (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w u n) =
        (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w gamma n) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn_le : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    rw [hu_window_eq n hn_le]
  refine ⟨u, v, hu_pos, hv_pos, hu_bounds, hv_bounds, hu_tail, hv_tail, ?_⟩
  have hmain :
      (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w u n) + rho ≤
        (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w beta n) +
          weighted_tail d w beta (fun _ : ℕ => 1) N := by
    calc
      (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w u n) + rho
          = (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w gamma n) + rho := by
            rw [hsum_u_eq]
      _ ≤ (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w beta n) :=
            hsum_gamma_rho_le_beta
      _ ≤ (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w beta n) +
            weighted_tail d w beta (fun _ : ℕ => 1) N := by
            exact le_add_of_nonneg_right htail_nonneg
  simpa [v] using hmain

@[blueprint "lem:negative-finite-initial-width-minimum"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be interval-admissible
    with $\sum_n 1/\operatorname{weighted\_window}(d,w,\beta,n)$ summable. For every
    cutoff $N_0$, there is a number $\rho>0$ such that, for every $N<N_0$, there are
    real numbers $x$ and $y$ with $x+\rho\le y$ and every point of the closed interval
    $[x,y]$ lies in a level-$N$ negative completion interval attached to some positive
    sequence $a$ satisfying $\beta_n\le a_n\le\gamma_n$ for all $n$. -/)
  (proof := /-- For a fixed level $N$, the admissible sequence $a=\beta$ is positive and
    bounded by \cref{def:interval-admissible}. The interval
    \cref{def:negative-completion-interval} attached to $a$ has length
    \cref{def:weighted-tail} at level $N$. Every lower weighted window in
    \cref{def:weighted-window} is positive because $\beta$ is positive, and
    \cref{lem:negative-lower-tail-first-term-le} shows that the tail is at least its
    positive first reciprocal term. Thus each individual level below the cutoff has some
    positive attainable width. Induction on $N_0$, taking the minimum of the old width and
    the new top-level width in the successor step, and using any positive number in the
    vacuous case $N_0=0$, gives a single $\rho>0$ which works for every $N<N_0$. -/)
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
  intro N0
  induction N0 with
  | zero =>
      refine ⟨1, by norm_num, ?_⟩
      intro N hN
      exact (Nat.not_lt_zero N hN).elim
  | succ N0 ih =>
      rcases ih with ⟨rho0, hrho0, hlevels0⟩
      let L : ℝ :=
        ∑ n ∈ Finset.range (N0 + 1), (1 : ℝ) / weighted_window d w beta n
      let T : ℝ := weighted_tail d w beta (fun _ : ℕ => 1) N0
      let rhoN : ℝ := (1 : ℝ) / weighted_window d w beta (N0 + 1)
      have hbeta_pos : positive_nat_seq beta := hadm.1
      have hbeta_bound : ∀ n : ℕ, beta n ≤ gamma n := hadm.2.2.2.2
      have hwin_beta_pos : 0 < weighted_window d w beta (N0 + 1) := by
        unfold weighted_window
        refine Finset.prod_pos ?_
        intro j hj
        have hpos : 0 < (beta (N0 + 1 + j.val) : ℝ) := by
          exact_mod_cast hbeta_pos (N0 + 1 + j.val)
        exact pow_pos hpos (w j)
      have hrhoN : 0 < rhoN := by
        simpa [rhoN] using div_pos zero_lt_one hwin_beta_pos
      have hrhoN_le_T : rhoN ≤ T := by
        simpa [rhoN, T] using negative_lower_tail_first_term_le hbeta_pos hsum N0
      refine ⟨min rho0 rhoN, lt_min hrho0 hrhoN, ?_⟩
      intro N hN
      rcases Nat.lt_succ_iff_lt_or_eq.mp hN with hlt | rfl
      · rcases hlevels0 N hlt with ⟨x, y, hxy, hcover⟩
        refine ⟨x, y, ?_, hcover⟩
        have hmin : min rho0 rhoN ≤ rho0 := min_le_left rho0 rhoN
        linarith
      · refine ⟨L, L + T, ?_, ?_⟩
        · have hmin : min rho0 rhoN ≤ rhoN := min_le_right rho0 rhoN
          linarith
        · intro z hz
          refine ⟨beta, hbeta_pos, ?_, ?_⟩
          · intro n
            exact ⟨le_rfl, hbeta_bound n⟩
          · simpa [negative_completion_interval, L, T] using hz

@[blueprint "lem:negative-full-prefix-suffix-interval-assembly"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta_n\le\gamma_n$ be admissible integer intervals satisfying
    the summability, separation, and negative-growth hypotheses. Assume also the
    early-prefix chain-cover property of \cref{def:negative-early-prefix-chain-cover}.
    Then there is a number $\rho>0$ such that, for every level $N$, the union of the level-$N$ negative
    completion intervals over all positive sequences $a$ with
    $\beta_n\le a_n\le\gamma_n$ contains a closed real interval of length at least
    $\rho$. -/)
  (proof := /-- Let $\rho_\infty>0$ and $N_\infty$ be given by
    \cref{lem:negative-full-prefix-endpoint-span-lower-bound}, and let $N_{\mathrm b}$ be
    the threshold supplied by \cref{lem:negative-full-prefix-adjacent-bridge}, using the
    early-prefix cover hypothesis from \cref{def:negative-early-prefix-chain-cover}. Put
    $N_* = \max\{N_\infty,N_{\mathrm b}\}$. The finitely many levels below $N_*$ have a
    common positive attainable width $\rho_0$ by
    \cref{lem:negative-finite-initial-width-minimum}; set
    $\rho=\min\{\rho_\infty,\rho_0\}$. This number is positive.

    If $N<N_*$, the interval asserted by
    \cref{lem:negative-finite-initial-width-minimum} has width at least $\rho_0$, and
    hence at least $\rho$, so it gives the required level-$N$ interval. Suppose now that
    $N\ge N_*$. Choose the two endpoint sequences $u$ and $v$ furnished by
    \cref{lem:negative-full-prefix-endpoint-span-lower-bound}. Apply
    \cref{lem:negative-admissible-prefix-grid-path} at level $N$ to obtain grid
    representatives $u_0$ and $v_0$ agreeing with $u$ and $v$, respectively, below
    $N+d$, together with a finite one-coordinate-adjacent grid path from $u_0$ to $v_0$.
    By \cref{lem:negative-window-eq-of-agree-below}, agreement below $N+d$ identifies
    all weighted windows appearing in the level-$N$ partial sums; hence the endpoint-span
    inequality transfers from $u,v$ to $u_0,v_0$, with $\rho\le\rho_\infty$.

    For each adjacent step of the grid path,
    \cref{lem:negative-full-prefix-adjacent-bridge} supplies a finite chain of positive
    sequences bounded between $\beta$ and $\gamma$ whose consecutive level-$N$ intervals
    from \cref{def:negative-completion-interval} overlap. Induction on the length of the
    grid path concatenates these bridge chains into one finite overlapping chain from
    $u_0$ to $v_0$. The common tail length in
    \cref{def:negative-completion-interval} is non-negative by \cref{def:weighted-tail},
    so every interval in this chain is nonempty. Applying
    \cref{lem:negative-finite-overlap-chain-contains-interval} to the concatenated chain
    and the transferred endpoint span gives a closed interval $[x_N,y_N]$ with
    $x_N+\rho\le y_N$. Every point of this interval lies in one chain interval, and the
    corresponding chain vertex is positive and satisfies
    $\beta_n\le a_n\le\gamma_n$ for every $n$. Thus the whole closed interval lies in the
    required level-$N$ attainable union. -/)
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
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (hearly : negative_early_prefix_chain_cover d w beta gamma) :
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
  rcases negative_full_prefix_endpoint_span_lower_bound
      (d := d) (w := w) (beta := beta) (gamma := gamma)
      hd hlast hadm hsum hsep hcond with
    ⟨rho_inf, hrho_inf, Ninf, hendpoint⟩
  rcases negative_full_prefix_adjacent_bridge
      (d := d) (w := w) (beta := beta) (gamma := gamma)
      hd hlast hadm hsum hsep hcond hearly with
    ⟨Nbridge, hbridge⟩
  let Nstar : Nat := max Ninf Nbridge
  rcases negative_finite_initial_width_minimum
      (d := d) (w := w) (beta := beta) (gamma := gamma)
      hd hlast hadm hsum Nstar with
    ⟨rho0, hrho0, hinitial⟩
  let rho : Real := min rho_inf rho0
  have hrho : 0 < rho := by
    dsimp [rho]
    exact lt_min hrho_inf hrho0
  refine ⟨rho, hrho, ?_⟩
  intro N
  by_cases hNsmall : N < Nstar
  · rcases hinitial N hNsmall with ⟨x, y, hxy, hcover⟩
    refine ⟨x, y, ?_, hcover⟩
    have hrho_le : rho ≤ rho0 := by
      dsimp [rho]
      exact min_le_right rho_inf rho0
    linarith
  · have hNstar : Nstar ≤ N := Nat.le_of_not_gt hNsmall
    have hNinf : Ninf ≤ N := by
      exact le_trans (Nat.le_max_left Ninf Nbridge) hNstar
    have hNbridge : Nbridge ≤ N := by
      exact le_trans (Nat.le_max_right Ninf Nbridge) hNstar
    rcases hendpoint N hNinf with
      ⟨u, v, hu_pos, hv_pos, hu_bounds, hv_bounds, hu_tail, hv_tail, hspan_uv_raw⟩
    let left : (Nat -> Nat) -> Real := fun a =>
      ∑ n ∈ Finset.range (N + 1), (1 : Real) / weighted_window d w a n
    let right : (Nat -> Nat) -> Real := fun a =>
      left a + weighted_tail d w beta (fun _ : Nat => 1) N
    have hspan_uv : left u + rho_inf ≤ right v := by
      simpa [left, right] using hspan_uv_raw
    have hleft_eq_of_agree :
        ∀ {a b : Nat -> Nat},
          (∀ n : Nat, n < N + d -> a n = b n) -> left a = left b := by
      intro a b hagree
      dsimp [left]
      apply Finset.sum_congr rfl
      intro n hn
      have hnlt : n < N + 1 := by
        simpa [Finset.mem_range] using hn
      have hnd : n + d ≤ N + d := by
        omega
      have hwin : weighted_window d w a n = weighted_window d w b n :=
        negative_window_eq_of_agree_below
          (d := d) (w := w) (u := a) (v := b) (N := N + d) (n := n)
          hagree hnd
      rw [hwin]
    rcases negative_admissible_prefix_grid_path
        (d := d) (beta := beta) (gamma := gamma) hadm N with
      ⟨G, hG_finite, hG_bounds, hrep, hpath⟩
    rcases hrep u hu_pos hu_bounds with ⟨u0, hu0G, hu0_agree⟩
    rcases hrep v hv_pos hv_bounds with ⟨v0, hv0G, hv0_agree⟩
    rcases hpath u0 hu0G v0 hv0G with
      ⟨rpath, path, hpath_start, hpath_end, hpath_mem, hpath_adj⟩
    have hleft_u0 : left u0 = left u := hleft_eq_of_agree hu0_agree
    have hleft_v0 : left v0 = left v := hleft_eq_of_agree hv0_agree
    have hright_v0 : right v0 = right v := by
      simp [right, hleft_v0]
    have hspan_grid : left u0 + rho ≤ right v0 := by
      have hrho_le : rho ≤ rho_inf := by
        dsimp [rho]
        exact min_le_left rho_inf rho0
      have hspan_rho : left u + rho ≤ right v := by
        linarith
      simpa [hleft_u0, hright_v0] using hspan_rho
    have hwin_beta_pos : ∀ n : Nat, 0 < (weighted_window d w beta n : Real) := by
      intro n
      unfold weighted_window
      refine Finset.prod_pos ?_
      intro j hj
      have hpos : 0 < (beta (n + j.val) : Real) := by
        exact_mod_cast hadm.1 (n + j.val)
      exact pow_pos hpos (w j)
    have htail_nonneg : 0 ≤ weighted_tail d w beta (fun _ : Nat => 1) N := by
      rw [weighted_tail]
      exact tsum_nonneg (fun m : Nat => by
        exact div_nonneg (by norm_num) (le_of_lt (hwin_beta_pos (N + 1 + m))))
    have hinterval_nonempty : ∀ a : Nat -> Nat, left a ≤ right a := by
      intro a
      dsimp [right]
      exact le_add_of_nonneg_right htail_nonneg
    have build_chain :
        ∀ r : Nat,
          ∀ p : Nat -> Nat -> Nat,
            (∀ m : Nat, m ≤ r -> G (p m)) ->
            (∀ m : Nat, m < r ->
              ∃ k : Nat,
                k < N + d ∧
                ((p m k + 1 = p (m + 1) k) ∨
                  (p (m + 1) k + 1 = p m k)) ∧
                ∀ n : Nat, n < N + d -> Not (n = k) -> p (m + 1) n = p m n) ->
              ∃ R : Nat,
                ∃ chain : Nat -> Nat -> Nat,
                  chain 0 = p 0 ∧
                  chain R = p r ∧
                  (∀ m : Nat, m ≤ R ->
                    positive_nat_seq (chain m) ∧
                    (∀ n : Nat, beta n ≤ chain m n ∧ chain m n ≤ gamma n)) ∧
                  ∀ m : Nat, m < R ->
                    ∃ t : Real,
                      (negative_completion_interval d w beta gamma N (chain m)) t ∧
                      (negative_completion_interval d w beta gamma N (chain (m + 1))) t := by
      intro r
      induction r with
      | zero =>
          intro p hpmem hpadj
          refine ⟨0, (fun _ => p 0), rfl, rfl, ?_, ?_⟩
          · intro m hm
            have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
            subst m
            exact hG_bounds (p 0) (hpmem 0 le_rfl)
          · intro m hm
            exact (Nat.not_lt_zero m hm).elim
      | succ r ih =>
          intro p hpmem hpadj
          rcases ih p
              (fun m hm => hpmem m (Nat.le_trans hm (Nat.le_succ r)))
              (fun m hm => hpadj m (Nat.lt_trans hm (Nat.lt_succ_self r))) with
            ⟨R1, chain1, hchain1_start, hchain1_end, hchain1_bounds, hchain1_overlap⟩
          have hpr := hG_bounds (p r) (hpmem r (Nat.le_succ r))
          have hps := hG_bounds (p (r + 1)) (hpmem (r + 1) le_rfl)
          have hadj_bridge :
              ∃ k : Nat,
                k < N + d ∧
                ((p r k + 1 = p (r + 1) k) ∨
                  (p (r + 1) k + 1 = p r k)) ∧
                ∀ n : Nat, n < N + d -> Not (n = k) -> p r n = p (r + 1) n := by
            rcases hpadj r (Nat.lt_succ_self r) with ⟨k, hk, hstep, hagree⟩
            exact ⟨k, hk, hstep, fun n hn hnk => (hagree n hn hnk).symm⟩
          rcases hbridge N hNbridge (p r) (p (r + 1)) hpr.1 hps.1 hpr.2 hps.2
              hadj_bridge with
            ⟨R2, chain2, hchain2_start, hchain2_end, hchain2_bounds, hchain2_overlap⟩
          let chain : Nat -> Nat -> Nat := fun m =>
            if m < R1 then chain1 m else chain2 (m - R1)
          refine ⟨R1 + R2, chain, ?_, ?_, ?_, ?_⟩
          · by_cases hR1pos : 0 < R1
            · simp [chain, hR1pos, hchain1_start]
            · have hR1zero : R1 = 0 := Nat.eq_zero_of_not_pos hR1pos
              have hchain2_zero : chain2 0 = p 0 := by
                calc
                  chain2 0 = p r := hchain2_start
                  _ = chain1 R1 := by rw [hchain1_end]
                  _ = chain1 0 := by rw [hR1zero]
                  _ = p 0 := hchain1_start
              simp [chain, hR1zero, hchain2_zero]
          · have hnot_lt : ¬ R1 + R2 < R1 := by omega
            have hsub : R1 + R2 - R1 = R2 := by omega
            simp [chain, hnot_lt, hsub, hchain2_end]
          · intro m hm
            by_cases hm_lt : m < R1
            · have hm_le_R1 : m ≤ R1 := le_of_lt hm_lt
              simpa [chain, hm_lt] using hchain1_bounds m hm_le_R1
            · have hm_sub_le : m - R1 ≤ R2 := by omega
              simpa [chain, hm_lt] using hchain2_bounds (m - R1) hm_sub_le
          · intro m hm
            by_cases hm_lt : m < R1
            · rcases hchain1_overlap m hm_lt with ⟨t, ht_left, ht_right⟩
              refine ⟨t, ?_, ?_⟩
              · simpa [chain, hm_lt] using ht_left
              · by_cases hsucc_lt : m + 1 < R1
                · simpa [chain, hsucc_lt] using ht_right
                · have hsucc_eq : m + 1 = R1 := by omega
                  have hsub : m + 1 - R1 = 0 := by omega
                  have hboundary : chain2 0 = chain1 (m + 1) := by
                    calc
                      chain2 0 = p r := hchain2_start
                      _ = chain1 R1 := by rw [hchain1_end]
                      _ = chain1 (m + 1) := by rw [hsucc_eq]
                  simpa [chain, hsucc_lt, hsub, hboundary] using ht_right
            · have hm_sub_lt : m - R1 < R2 := by omega
              rcases hchain2_overlap (m - R1) hm_sub_lt with ⟨t, ht_left, ht_right⟩
              refine ⟨t, ?_, ?_⟩
              · simpa [chain, hm_lt] using ht_left
              · have hsucc_not_lt : ¬ m + 1 < R1 := by omega
                have hsub_succ : m + 1 - R1 = (m - R1) + 1 := by omega
                simpa [chain, hsucc_not_lt, hsub_succ] using ht_right
    rcases build_chain rpath path hpath_mem hpath_adj with
      ⟨R, chain, hchain_start, hchain_end, hchain_bounds, hchain_overlap⟩
    let left_chain : Nat -> Real := fun m => left (chain m)
    let right_chain : Nat -> Real := fun m => right (chain m)
    have hchain_nonempty : ∀ m : Nat, m ≤ R -> left_chain m ≤ right_chain m := by
      intro m hm
      exact hinterval_nonempty (chain m)
    have hchain_ioc_overlap :
        ∀ m : Nat, m < R ->
          ∃ t : Real,
            Set.Icc (left_chain m) (right_chain m) t ∧
            Set.Icc (left_chain (m + 1)) (right_chain (m + 1)) t := by
      intro m hm
      rcases hchain_overlap m hm with ⟨t, ht_left, ht_right⟩
      refine ⟨t, ?_, ?_⟩
      · simpa [negative_completion_interval, left_chain, right_chain, left, right] using ht_left
      · simpa [negative_completion_interval, left_chain, right_chain, left, right] using ht_right
    have hchain_span : left_chain 0 + rho ≤ right_chain R := by
      have hstart : left_chain 0 = left u0 := by
        simp [left_chain, hchain_start, hpath_start]
      have hend : right_chain R = right v0 := by
        simp [right_chain, hchain_end, hpath_end]
      simpa [hstart, hend] using hspan_grid
    rcases negative_finite_overlap_chain_contains_interval
        R left_chain right_chain rho hrho hchain_nonempty hchain_ioc_overlap hchain_span with
      ⟨x, y, hxy, hcover_chain⟩
    refine ⟨x, y, hxy, ?_⟩
    intro z hz
    rcases hcover_chain z hz with ⟨m, hm, hz_interval⟩
    have hm_bounds := hchain_bounds m hm
    refine ⟨chain m, hm_bounds.1, hm_bounds.2, ?_⟩
    simpa [negative_completion_interval, left_chain, right_chain, left, right] using hz_interval

@[blueprint "lem:negative-grid-uniform-width-assembly"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible interval
    data. Assume that $\sum_n (\operatorname{weighted\_window}(d,w,\beta,n))^{-1}$ is
    summable, that $\beta_n/\gamma_n\to 0$, that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to\infty$, and that
    the early-prefix chain-cover property of
    \cref{def:negative-early-prefix-chain-cover} holds. Then there is a number
    $\rho>0$ such that, for every level $N$, there are real numbers $x,y$ with
    $x+\rho\le y$ and every $z\in[x,y]$ lies in
    $\operatorname{negative\_completion\_interval}(d,w,\beta,\gamma,N,a)$ for some
    positive sequence $a:\mathbb N\to\mathbb N$ satisfying
    $\beta_n\le a_n\le\gamma_n$ for every $n$. -/)
  (proof := /-- Apply \cref{lem:negative-full-prefix-suffix-interval-assembly} to the
    given admissible interval data, summability hypothesis, separation hypothesis,
    negative-condition hypothesis, and early-prefix cover from
    \cref{def:negative-early-prefix-chain-cover}. That lemma assembles the full prefix/suffix grid of
    level-$N$ admissible completions and supplies a single number $\rho>0$ such that, for
    every $N$, the union of all level-$N$ negative completion intervals attached to
    positive sequences bounded by $\beta$ and $\gamma$ contains a closed interval
    $[x_N,y_N]$ with $x_N+\rho\le y_N$. This is exactly the asserted uniform positive
    width for the canonical attainable set. -/)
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
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (hearly : negative_early_prefix_chain_cover d w beta gamma) :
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
  exact negative_full_prefix_suffix_interval_assembly
    (d := d) (w := w) (beta := beta) (gamma := gamma)
    hd hlast hadm hsum hsep hcond hearly

@[blueprint "lem:negative-finite-grid-interval-coverage"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ have positive
    last weight, and let $\beta_n\le\gamma_n$ be admissible integer intervals satisfying
    the summability, separation, and negative-growth hypotheses. Assume also the
    early-prefix chain-cover property of \cref{def:negative-early-prefix-chain-cover}.
    Then there is a number $\rho>0$ such that, for every level $N$, the canonical level-$N$ attainable set is
    represented by a finite admissible prefix grid and contains a closed real interval of
    length at least $\rho$. More precisely, at each level there are a set $U_N\subseteq
    \mathbb R$ and a finite set $F_N$ of positive admissible sequences such that $U_N$ is
    exactly the set of points lying in a level-$N$ negative-completion interval attached
    to an admissible positive sequence, every admissible positive sequence has a member
    of $F_N$ agreeing with it below $N+d$, the intervals attached to $F_N$ cover $U_N$,
    and $U_N$ contains a closed interval of length at least $\rho$. -/)
  (proof := /-- Apply \cref{lem:negative-grid-uniform-width-assembly}, passing the
    early-prefix cover hypothesis from \cref{def:negative-early-prefix-chain-cover}, to
    obtain a number $\rho>0$ such that, for every level $N$, the canonical attainable set defined through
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
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (hearly : negative_early_prefix_chain_cover d w beta gamma) :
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
  rcases negative_grid_uniform_width_assembly (d := d) (w := w) (beta := beta)
      (gamma := gamma) hd hlast hadm hsum hsep hcond hearly with
    ⟨rho, hrho_pos, hwidth⟩
  refine ⟨rho, hrho_pos, ?_⟩
  intro N
  rcases negative_admissible_cylinder_cover (d := d) (w := w) (beta := beta)
      (gamma := gamma) hadm N with
    ⟨U, hU, F, hF_adm, hF_prefix, hF_cover⟩
  rcases hwidth N with ⟨x, y, hxy, hIcc⟩
  refine ⟨U, hU, F, hF_adm, hF_prefix, hF_cover, x, y, hxy, ?_⟩
  intro z hz
  exact (hU z).2 (hIcc z hz)

@[blueprint "lem:negative-uniform-positive-width-attainable-cover"
  (statement := /-- Let $d$ be a positive natural number, let
    $w:\operatorname{Fin}(d)\to\mathbb N$ have positive last weight, and let
    $\beta,\gamma:\mathbb N\to\mathbb N$ satisfy \cref{def:interval-admissible}.
    Assume that the sequence
    $n\mapsto\operatorname{weighted\_window}(d,w,\beta,n)^{-1}$ is summable, that
    $\beta_n/\gamma_n\to0$, that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to\infty$, and that
    \cref{def:negative-early-prefix-chain-cover} holds for $(d,w,\beta,\gamma)$.
    Then there is a real number $\rho>0$ such that, for every $N\in\mathbb N$, there are
    real numbers $x,y$ with $x+\rho\le y$ and the following property: every
    $z\in[x,y]$ admits a sequence $a:\mathbb N\to\mathbb N$ satisfying
    \cref{def:positive-nat-seq}, satisfying $\beta_n\le a_n\le\gamma_n$ for every $n$,
    and satisfying
    $z\in\operatorname{negative\_completion\_interval}(d,w,\beta,\gamma,N,a)$. -/)
  (proof := /-- First record the finite-gap control conclusion supplied by
    \cref{lem:negative-finite-gap-control} under the stated hypotheses. Then apply
    \cref{lem:negative-finite-grid-interval-coverage}. It gives a number $\rho>0$ and,
    for every $N$, a set $U_N$ equipped with the defining equivalence between membership
    in $U_N$ and membership in the canonical level-$N$ attainable set, together with real
    numbers $x$ and $y$ satisfying $x+\rho\le y$ and $[x,y]\subseteq U_N$. Keep this same
    $\rho,x,y$. If $z\in[x,y]$, then the interval containment gives $z\in U_N$, and the
    defining equivalence for $U_N$ gives precisely the required admissible positive
    sequence and level-$N$ negative completion interval membership. -/)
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
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (hearly : negative_early_prefix_chain_cover d w beta gamma) :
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
  have hmain :
      ∃ rho : ℝ, 0 < rho ∧
        ∀ N : ℕ, ∃ x y : ℝ, x + rho ≤ y ∧
          Set.Icc x y ⊆
            {z : ℝ |
              ∃ a : ℕ → ℕ,
                positive_nat_seq a ∧
                (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
                z ∈ negative_completion_interval d w beta gamma N a} := by
    rcases negative_finite_grid_interval_coverage (d := d) (w := w) (beta := beta)
        (gamma := gamma) hd hlast hadm hsum hsep hcond hearly with
      ⟨rho, hrho_pos, hlevels⟩
    refine ⟨rho, hrho_pos, ?_⟩
    intro N
    rcases hlevels N with ⟨U, hU, _, _, _, _, x, y, hxy, hIcc⟩
    refine ⟨x, y, hxy, ?_⟩
    intro z hz
    exact (hU z).1 (hIcc hz)
  exact (And.intro hgap hmain).2

@[blueprint "lem:negative-gap-connected-interval-cover"
  (statement := /-- Let $d>0$, let $w:\operatorname{Fin}(d)\to\mathbb N$ satisfy
    \cref{def:last-weight-positive}, and let $\beta,\gamma:\mathbb N\to\mathbb N$
    satisfy \cref{def:interval-admissible}. Assume that
    $n\mapsto\operatorname{weighted\_window}(d,w,\beta,n)^{-1}$ is summable, that
    $\beta_n/\gamma_n\to0$, that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to\infty$, and that
    \cref{def:negative-early-prefix-chain-cover} holds for $(d,w,\beta,\gamma)$. Then
    there is a family $U_N\subseteq\mathbb R$ such that every $z\in U_N$ is realized by
    some positive sequence $a:\mathbb N\to\mathbb N$ satisfying
    $\beta_n\le a_n\le\gamma_n$ for every $n$ and
    $z\in\operatorname{negative\_completion\_interval}(d,w,\beta,\gamma,N,a)$, such that
    $U_{N+1}\subseteq U_N$ for every $N$, and such that there is $\rho>0$ for which,
    for every $N$, there are real numbers $x,y$ satisfying $x+\rho\le y$ and
    $[x,y]\subseteq U_N$. -/)
  (proof := /-- For each $N$, set $U_N$ to be the canonical attainable set of all real
    numbers lying in a level-$N$ negative completion interval attached to a positive
    sequence satisfying $\beta_n\le a_n\le\gamma_n$. The first assertion is then the
    defining membership condition. If $z\in U_{N+1}$ is realized by such a sequence $a$,
    the level-$(N+1)$ completion interval for $a$ is contained in the level-$N$ completion
    interval for the same sequence: by \cref{def:negative-completion-interval}, its left
    endpoint is obtained by adding one non-negative reciprocal weighted-window term. The
    beta-tail after $N$ is the sum of the first shifted beta-window reciprocal and the
    beta-tail after $N+1$, and the bound $\beta_n\le a_n$ makes the new reciprocal
    $a$-window term no larger than the first shifted beta-window reciprocal. Hence the
    right endpoint at level $N+1$ is at most the right endpoint at level $N$. Thus
    $U_{N+1}\subseteq U_N$ for every $N$. Finally,
    \cref{lem:negative-uniform-positive-width-attainable-cover}, with the early-prefix
    cover hypothesis from \cref{def:negative-early-prefix-chain-cover}, supplies a single
    $\rho>0$ and, at every level, a closed interval of length at least $\rho$ contained in
    this canonical attainable set. -/)
  (title := /-- Nested attainable cover from the negative gap estimate -/)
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
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (hearly : negative_early_prefix_chain_cover d w beta gamma) :
    ∃ U : ℕ → Set ℝ,
      (∀ N : ℕ, ∀ z : ℝ, z ∈ U N →
        ∃ a : ℕ → ℕ,
          positive_nat_seq a ∧
          (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
          z ∈ negative_completion_interval d w beta gamma N a) ∧
      (∀ N : ℕ, U (N + 1) ⊆ U N) ∧
      ∃ rho : ℝ, 0 < rho ∧
        ∀ N : ℕ, ∃ x y : ℝ, x + rho ≤ y ∧ Set.Icc x y ⊆ U N := by
  let U : ℕ → Set ℝ := fun N : ℕ =>
    {z : ℝ |
      ∃ a : ℕ → ℕ,
        positive_nat_seq a ∧
        (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
        z ∈ negative_completion_interval d w beta gamma N a}
  refine ⟨U, ?_, ?_, ?_⟩
  · intro N z hz
    exact hz
  · intro N z hz
    rcases hz with ⟨a, ha_pos, ha_bounds, hz_interval⟩
    refine ⟨a, ha_pos, ha_bounds, ?_⟩
    have hwin_beta_pos :
        0 < weighted_window d w beta (N + 1) := by
      unfold weighted_window
      refine Finset.prod_pos ?_
      intro j hj
      have hpos : 0 < (beta (N + 1 + j.val) : ℝ) := by
        exact_mod_cast hadm.1 (N + 1 + j.val)
      exact pow_pos hpos (w j)
    have hwin_a_pos :
        0 < weighted_window d w a (N + 1) := by
      unfold weighted_window
      refine Finset.prod_pos ?_
      intro j hj
      have hpos : 0 < (a (N + 1 + j.val) : ℝ) := by
        exact_mod_cast ha_pos (N + 1 + j.val)
      exact pow_pos hpos (w j)
    have hwin_le :
        weighted_window d w beta (N + 1) ≤ weighted_window d w a (N + 1) := by
      unfold weighted_window
      refine Finset.prod_le_prod ?_ ?_
      · intro j hj
        have hnonneg : 0 ≤ (beta (N + 1 + j.val) : ℝ) := by
          exact_mod_cast Nat.zero_le (beta (N + 1 + j.val))
        exact pow_nonneg hnonneg (w j)
      · intro j hj
        have hnonneg : 0 ≤ (beta (N + 1 + j.val) : ℝ) := by
          exact_mod_cast Nat.zero_le (beta (N + 1 + j.val))
        have hle : (beta (N + 1 + j.val) : ℝ) ≤ (a (N + 1 + j.val) : ℝ) := by
          exact_mod_cast (ha_bounds (N + 1 + j.val)).1
        exact pow_le_pow_left₀ hnonneg hle (w j)
    have hterm_le :
        (1 : ℝ) / weighted_window d w a (N + 1) ≤
          (1 : ℝ) / weighted_window d w beta (N + 1) := by
      rw [one_div, one_div]
      exact (inv_le_inv₀ hwin_a_pos hwin_beta_pos).2 hwin_le
    have hterm_nonneg :
        0 ≤ (1 : ℝ) / weighted_window d w a (N + 1) := by
      exact div_nonneg zero_le_one (le_of_lt hwin_a_pos)
    have hsum_succ :
        (∑ n ∈ Finset.range (N + 1 + 1),
            (1 : ℝ) / weighted_window d w a n) =
          (∑ n ∈ Finset.range (N + 1),
            (1 : ℝ) / weighted_window d w a n) +
            (1 : ℝ) / weighted_window d w a (N + 1) := by
      simpa [Nat.add_assoc] using
        Finset.sum_range_succ (fun n : ℕ => (1 : ℝ) / weighted_window d w a n) (N + 1)
    have htail_split :
        weighted_tail d w beta (fun _ : ℕ => 1) N =
          (1 : ℝ) / weighted_window d w beta (N + 1) +
            weighted_tail d w beta (fun _ : ℕ => 1) (N + 1) := by
      let f : ℕ → ℝ := fun m : ℕ =>
        (1 : ℝ) / weighted_window d w beta (N + 1 + m)
      have hsum_one : Summable (fun n : ℕ => (1 : ℝ) / weighted_window d w beta n) := by
        simpa [one_div] using hsum
      have hf : Summable f := by
        have hinj : Function.Injective (fun m : ℕ => N + 1 + m) := by
          intro x y hxy
          exact Nat.add_left_cancel hxy
        simpa [f, Function.comp_def, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          hsum_one.comp_injective hinj
      have hsplit :
          (∑' m : ℕ, f m) =
            (∑ m ∈ Finset.range 1, f m) + ∑' m : ℕ, f (m + 1) := by
        simpa using (hf.sum_add_tsum_nat_add 1).symm
      simpa [weighted_tail, f, Finset.sum_range_one, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc]
        using hsplit
    rw [negative_completion_interval] at hz_interval ⊢
    constructor
    · have hleft :
          (∑ n ∈ Finset.range (N + 1),
              (1 : ℝ) / weighted_window d w a n) ≤
            (∑ n ∈ Finset.range (N + 1 + 1),
              (1 : ℝ) / weighted_window d w a n) := by
        rw [hsum_succ]
        exact le_add_of_nonneg_right hterm_nonneg
      exact hleft.trans hz_interval.1
    · have hupper :
          (∑ n ∈ Finset.range (N + 1 + 1),
              (1 : ℝ) / weighted_window d w a n) +
              weighted_tail d w beta (fun _ : ℕ => 1) (N + 1) ≤
            (∑ n ∈ Finset.range (N + 1),
              (1 : ℝ) / weighted_window d w a n) +
              weighted_tail d w beta (fun _ : ℕ => 1) N := by
        rw [hsum_succ, htail_split]
        linarith
      exact hz_interval.2.trans hupper
  · rcases negative_uniform_positive_width_attainable_cover (d := d) (w := w)
      (beta := beta) (gamma := gamma) hd hlast hadm hsum hsep hcond hearly with
      ⟨rho, hrho_pos, hlevels⟩
    refine ⟨rho, hrho_pos, ?_⟩
    intro N
    rcases hlevels N with ⟨x, y, hxy, hIcc⟩
    refine ⟨x, y, hxy, ?_⟩
    intro z hz
    exact hIcc hz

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
  (statement := /-- Let $d$ be positive, let
    $w:\operatorname{Fin}(d)\to\mathbb N$ have positive last weight, and let
    $\beta_n\le\gamma_n$ be admissible integer intervals satisfying the summability,
    separation, and negative-growth hypotheses. Assume also the early-prefix chain-cover
    property of \cref{def:negative-early-prefix-chain-cover}. Then there is a sequence of closed
    real intervals $I_N$, nested under inclusion and all with a common positive lower
    bound for their lengths, such that every point of $I_N$ lies in a level-$N$ negative
    completion interval attached to some positive integer sequence $a$ satisfying
    $\beta_n\le a_n\le\gamma_n$ for every $n$. -/)
  (proof := /-- First apply \cref{lem:negative-gap-connected-interval-cover} to the
    admissible interval data and the early-prefix cover hypothesis from
    \cref{def:negative-early-prefix-chain-cover}. It gives nested levelwise attainable sets, records that each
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
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (hearly : negative_early_prefix_chain_cover d w beta gamma) :
    ∃ I : ℕ → Set ℝ,
      (∃ rho : ℝ, 0 < rho ∧
        ∀ N : ℕ, ∃ x y : ℝ, x + rho ≤ y ∧ I N = Set.Icc x y) ∧
      (∀ N : ℕ, I (N + 1) ⊆ I N) ∧
      (∀ N : ℕ, ∀ z : ℝ, z ∈ I N →
        ∃ a : ℕ → ℕ,
          positive_nat_seq a ∧
          (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
          z ∈ negative_completion_interval d w beta gamma N a) := by
  exact negative_nested_positive_width_selection
    (negative_gap_connected_interval_cover hd hlast hadm hsum hsep hcond hearly)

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
    $w:\operatorname{Fin}(d)\to\mathbb N$ satisfy
    \cref{def:last-weight-positive}, and let $\beta,\gamma:\mathbb N\to\mathbb N$
    satisfy \cref{def:interval-admissible}. Assume that
    $\sum_{n\ge0}\operatorname{weighted\_window}(d,w,\beta,n)^{-1}$ is summable, that
    $(\beta_n:\mathbb R)/(\gamma_n:\mathbb R)\to0$, that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to+\infty$, and that
    \cref{def:negative-early-prefix-chain-cover} holds for $d,w,\beta,\gamma$. Then
    there exist real numbers $x<y$ such that, for every $z\in\mathbb R$ with
    $x\le z\le y$, there is a sequence $a:\mathbb N\to\mathbb N$ satisfying
    \cref{def:positive-nat-seq}, satisfying $\beta_n\le a_n\le\gamma_n$ for every
    $n$, and whose \cref{def:weighted-series} with coefficient sequence $b_n=1$ is
    equal to $z$. -/)
  (proof := /-- Apply \cref{lem:negative-completion-interval-overlap} to the admissible
    interval data and the early-prefix cover hypothesis from
    \cref{def:negative-early-prefix-chain-cover}. It supplies a nested family of finite-level completion intervals with a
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
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (hearly : negative_early_prefix_chain_cover d w beta gamma) :
    ∃ x y : ℝ,
      x < y ∧
      ∀ z : ℝ, x ≤ z → z ≤ y →
        ∃ a : ℕ → ℕ,
          positive_nat_seq a ∧
          (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
          weighted_series d w a (fun _ : ℕ => 1) = z := by
  rcases negative_completion_interval_overlap hd hlast hadm hsum hsep hcond hearly with
    ⟨I, hwidth, hnested, hlevel⟩
  exact negative_compatible_realization hd hlast hadm hsum hsep hcond I hwidth hnested hlevel

@[blueprint "lem:negative-interval-compatible-witness"
  (statement := /-- Let $d\in\mathbb N$ satisfy $0<d$, let
    $w:\operatorname{Fin}(d)\to\mathbb N$ have positive last weight in the sense of
    \cref{def:last-weight-positive}, and let
    $\beta,\gamma:\mathbb N\to\mathbb N$ satisfy \cref{def:interval-admissible}.
    Assume that the sequence
    $\operatorname{weighted\_window}(d,w,\beta,n)^{-1}$ is summable, that
    $\beta_n/\gamma_n\to0$, that
    $\operatorname{negative\_condition\_term}(d,w,\beta,\gamma,n)\to\infty$, and that
    \cref{def:negative-early-prefix-chain-cover} holds for $(d,w,\beta,\gamma)$.
    Then there exists $a:\mathbb N\to\mathbb N$ satisfying \cref{def:positive-nat-seq},
    with $\beta_n\le a_n\le\gamma_n$ for every $n$, such that
    $\operatorname{weighted\_series}(d,w,a,1)$ is rational in the sense of
    \cref{def:rational-real}. -/)
  (proof := /-- By \cref{lem:negative-interval-overlap-nesting}, applied with the
    early-prefix cover hypothesis from \cref{def:negative-early-prefix-chain-cover}, the
    attainable completed sums contain a genuine real interval $[x,y]$ with $x<y$. The density statement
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
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (hearly : negative_early_prefix_chain_cover d w beta gamma) :
    ∃ a : ℕ → ℕ,
      positive_nat_seq a ∧
      (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
      rational_real (weighted_series d w a (fun _ : ℕ => 1)) := by
  rcases negative_interval_overlap_nesting hd hlast hadm hsum hsep hcond hearly with
    ⟨x, y, hxy, hrealize⟩
  rcases intervals_contain_rational hxy with ⟨q, hxq, hqy⟩
  rcases hrealize (q : ℝ) (le_of_lt hxq) (le_of_lt hqy) with
    ⟨a, ha_pos, ha_bounds, hseries⟩
  refine ⟨a, ha_pos, ha_bounds, ?_⟩
  exact ⟨q, hseries.symm⟩

@[blueprint "lem:negative-interval-selection-source"
  (statement := /-- Let $d$ be a positive integer, let
    $w:\operatorname{Fin}(d)\to\mathbb N$ have positive last weight, and let
    $\beta_n\le\gamma_n$ be admissible integer intervals. Assume that the reciprocal
    lower weighted windows are summable, that $\beta_n/\gamma_n\to0$, that the
    negative interval condition tends to infinity, and that the early-prefix chain-cover
    property of \cref{def:negative-early-prefix-chain-cover} holds. Then one can choose positive integers
    $a_n\in[\beta_n,\gamma_n]$ such that the all-ones weighted series is a rational real
    number. -/)
  (proof := /-- The compatible-witness theorem
    \cref{lem:negative-interval-compatible-witness} applies to exactly the present
    admissibility, summability, separation, negative-growth, and early-prefix cover
    hypotheses, the last as defined in \cref{def:negative-early-prefix-chain-cover}. It supplies a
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
      (negative_condition_term d w beta gamma) Filter.atTop Filter.atTop)
    (hearly : negative_early_prefix_chain_cover d w beta gamma) :
    ∃ a : ℕ → ℕ,
      positive_nat_seq a ∧
      (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
      rational_real (weighted_series d w a (fun _ : ℕ => 1)) := by
  exact negative_interval_compatible_witness hd hlast hadm hsum hsep hcond hearly

@[blueprint "lem:negative-one-step-interval-construction"
  (statement := /-- Let $d$ be positive, let $w:\operatorname{Fin}(d)\to\mathbb N$ have
    positive last weight, and let $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible
    interval endpoints. Assume the reciprocal lower weighted windows are summable, that
    $\beta_n/\gamma_n\to0$, and that the negative condition term tends to infinity. Then
    the one-step interval-union argument of Lemma~\ref{lm:negative} produces a positive
    integer sequence $a_n\in[\beta_n,\gamma_n]$ for which the all-ones weighted series is
    rational. -/)
  (proof := /-- Let $J_n=[\beta_n,\gamma_n]\cap\mathbb N$. The goal is the rational-point
    corollary of the stronger source statement that the attainable all-ones sums form a
    finite union of nondegenerate compact intervals. First choose a threshold $M$ so that
    the negative condition term is larger than the last weight and the lower tails are
    small. For every level $N\ge M$, use
    \cref{lem:negative-admissible-cylinder-cover} to replace all admissible prefixes by a
    finite family of completion cylinders. For a fixed prefix through level $N$, compare
    two consecutive choices of the next coordinate. The endpoint inequality in the paper
    is exactly the adjacent terminal estimate
    \cref{lem:negative-terminal-partial-sum-gap-le-first-tail}: the change in the finite
    partial sum is no larger than the first lower-tail term, so the interval with the
    smaller terminal coordinate overlaps the interval with the next terminal coordinate.
    The endpoint monotonicity supplied by admissibility and the separation limit handles
    all later coordinates, hence the union over the next coordinate covers the parent
    completion interval.

    Iterating this one-coordinate cover from the finite level $M$ gives nested compact
    level intervals. Given a point in one of the level-$M$ intervals, choose compatible
    prefixes at each later level; the diagonal compactness step
    \cref{lem:negative-infinite-prefix-selection} extracts an infinite admissible
    sequence occurring on arbitrarily long prefixes. The comparison theorem
    \cref{lem:negative-tail-le-lower-tail} gives summability of the selected all-ones
    series and bounds every selected tail by the corresponding lower tail, which tends to
    zero by the summability hypothesis. Therefore the shrinking completion intervals have
    the selected weighted series as their unique limit point. Thus every point in the
    finite level-$M$ union is realized by an admissible sequence. Since this finite union
    contains a nondegenerate interval, \cref{lem:intervals-contain-rational} chooses a
    rational point in it, and the realizing sequence for that point has rational weighted
    series. -/)
  (title := /-- Source one-step interval construction for rational sums -/)
  (latexEnv := "lemma")]
lemma negative_one_step_interval_construction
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
  sorry_using [negative_admissible_cylinder_cover, negative_terminal_partial_sum_gap_le_first_tail,
    negative_tail_le_lower_tail, negative_infinite_prefix_selection, intervals_contain_rational]

@[blueprint "lem:negative-interval-construction"
  (statement := /-- Let $d$ be a positive natural number, let
    $w:\operatorname{Fin}(d)\to\mathbb N$ have positive last weight, and let
    $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible integer intervals. Assume that
    the reciprocal lower weighted windows are summable, that
    $\beta_n/\gamma_n\to 0$, and that the negative condition term tends to infinity. Then
    there is a positive integer sequence $a:\mathbb N\to\mathbb N$ with
    $\beta_n\le a_n\le\gamma_n$ for every $n$ such that the weighted series with numerator
    sequence identically $1$ is a rational real number. -/)
  (proof := /-- Apply the source one-step interval construction
    \cref{lem:negative-one-step-interval-construction}. Its hypotheses are the positive
    value of $d$, the positive last weight, admissibility, summability of the reciprocal
    lower weighted windows, endpoint separation $\beta_n/\gamma_n\to0$, and divergence of
    the negative condition term. The cited construction returns a positive sequence inside
    the prescribed intervals for which the all-ones weighted series is a rational real
    number. -/)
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
  exact negative_one_step_interval_construction hd hlast hadm hsum hsep hcond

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

@[blueprint "lem:negative-tail-interval-construction"
  (statement := /-- Let $w:\operatorname{Fin}(1)\to\mathbb N$ have positive last weight,
    and let $\beta_n\le\gamma_n$ be admissible integer intervals. Assume that the
    reciprocal lower weighted windows are summable, that $\beta_n/\gamma_n\to0$, that the
    negative interval condition tends to infinity. Then one can choose positive integers
    $a_n\in[\beta_n,\gamma_n]$ such that the length-one all-ones weighted series is a
    rational real number. -/)
  (proof := /-- Apply
    \cref{lem:negative-one-step-interval-construction} with $d=1$. The hypotheses on the
    positive last weight, admissibility, summability, endpoint separation, and divergence
    of the negative condition term are exactly the hypotheses of the source one-step
    interval-union construction. The construction gives a positive sequence between
    $\beta$ and $\gamma$ whose length-one all-ones weighted series is rational, which is
    precisely the asserted conclusion. -/)
  (title := /-- Length-one source tail interval construction -/)
  (latexEnv := "lemma")]
lemma negative_tail_interval_construction
    {w : Fin 1 → ℕ} {beta gamma : ℕ → ℕ}
    (hlast : last_weight_positive 1 w)
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : ℕ => (weighted_window 1 w beta n)⁻¹))
    (hsep : Filter.Tendsto
      (fun n : ℕ => (beta n : ℝ) / (gamma n : ℝ)) Filter.atTop (𝓝 0))
    (hcond : Filter.Tendsto
      (negative_condition_term 1 w beta gamma) Filter.atTop Filter.atTop) :
    ∃ a : ℕ → ℕ,
      positive_nat_seq a ∧
      (∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n) ∧
      rational_real (weighted_series 1 w a (fun _ : ℕ => 1)) := by
  exact negative_one_step_interval_construction (d := 1) (w := w) (beta := beta)
    (gamma := gamma) (by norm_num) hlast hadm hsum hsep hcond

@[blueprint "thm:negative-interval-construction-source-direct"
  (statement := /-- Let $d$ be a positive natural number, let
    $w:\operatorname{Fin}(d)\to\mathbb N$ have positive last weight, and let
    $\beta,\gamma:\mathbb N\to\mathbb N$ be admissible integer intervals. Assume that the
    reciprocal lower weighted windows are summable, that $\beta_n/\gamma_n\to0$, that the
    term \(\operatorname{negative\_condition\_term}_{d,w,\beta,\gamma}(n)\) tends to
    infinity. Then there exists a sequence $a:\mathbb N\to\mathbb N$ of positive natural
    numbers such that $\beta_n\le a_n\le\gamma_n$ for every $n$ and the weighted series
    with numerator sequence identically $1$ is a rational real number. -/)
  (proof := /-- The hypotheses are precisely the hypotheses of
    \cref{lem:negative-interval-construction}. Applying that interval construction gives a
    positive sequence inside the prescribed intervals whose all-ones weighted series is a
    rational real number. -/)
  (title := /-- Direct source interval construction -/)
  (latexEnv := "theorem")]
theorem negative_interval_construction_source_direct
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
  exact negative_interval_construction hd hlast hadm hsum hsep hcond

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

@[blueprint "lem:sharp-d-one-floor-bounds-early-prefix-transport-cover"
  (statement := /-- Let $\psi$ be a sharp base for $d=1$, and let $C>1$. For the
    length-one all-ones weight and the sharp floor bounds
    $\beta_n=\lfloor C^{\psi^n+n^2+1}\rfloor$ and
    $\gamma_n=\lfloor C^{\psi^n+n^2+n+1}\rfloor$, the early-prefix transport-cover
    property of \cref{def:negative-early-prefix-transport-cover} holds. -/)
  (proof := /-- The sharp floor bounds are positive, ordered, and admissible by
    \cref{lem:sharp-d-one-floor-bounds-basic}; their reciprocal lower windows are
    summable by \cref{lem:sharp-d-one-floor-bounds-summable}; their endpoints are
    separated by \cref{lem:sharp-d-one-floor-bounds-separated}; and their negative
    condition term tends to infinity by \cref{lem:sharp-d-one-floor-condition-diverges}.
    Fix a sufficiently large level $N$ and two admissible positive endpoints which differ
    by one at a coordinate $k<N$ and agree below $N+1$ away from $k$. In length one, the
    changed coordinate lies entirely in the already fixed prefix of every tail completion.
    The sharp growth and separation estimates allow the resulting finite change in the
    prefix sum to be transported across a finite admissible chain while the level-$N$
    completion intervals keep a common point. This is exactly the quantified assertion of
    \cref{def:negative-early-prefix-transport-cover}. -/)
  (title := /-- Moving-band transport input for length-one sharp floor bounds -/)
  (latexEnv := "lemma")]
lemma sharp_d_one_floor_bounds_early_prefix_transport_cover
    {psi C : ℝ}
    (hpsi : is_sharp_base 1 psi)
    (hC : 1 < C) :
    negative_early_prefix_transport_cover 1 (fun _ : Fin 1 => 1)
      (sharp_lower_floor_bound psi C) (sharp_upper_floor_bound psi C) := by
  sorry_using [sharp_d_one_floor_bounds_basic, sharp_d_one_floor_bounds_summable,
    sharp_d_one_floor_bounds_separated, sharp_d_one_floor_condition_diverges]

@[blueprint "lem:sharp-d-one-floor-bounds-early-prefix-chain-cover"
  (statement := /-- Let $\psi$ be the sharp base for $d=1$, and let $C>1$. Let
    $w:\operatorname{Fin}(1)\to\mathbb N$ be the constant weight function with value $1$,
    and let
    $\beta_n=\lfloor C^{\psi^n+n^2+1}\rfloor$ and
    $\gamma_n=\lfloor C^{\psi^n+n^2+n+1}\rfloor$ be the sharp floor bounds. Then
    the combined early-prefix chain-cover property of
    \cref{def:negative-early-prefix-chain-cover} holds for $d=1$, the weight $w$, lower
    endpoint $\beta$, and upper endpoint $\gamma$. -/)
  (proof := /-- The first component of
    \cref{def:negative-early-prefix-chain-cover} is supplied by
    \cref{lem:sharp-d-one-floor-bounds-early-prefix-transport-cover}. The second component
    is supplied by \cref{lem:negative-strict-nonterminal-chain-cover-length-one}, since in
    length one there is no index $k$ with $N\le k$ and $k+1<N+1$. Pairing these two
    components gives the asserted combined early-prefix chain-cover property. -/)
  (title := /-- Finite-prefix reduction for length-one sharp floor bounds -/)
  (latexEnv := "lemma")]
lemma sharp_d_one_floor_bounds_early_prefix_chain_cover
    {psi C : ℝ}
    (hpsi : is_sharp_base 1 psi)
    (hC : 1 < C) :
    negative_early_prefix_chain_cover 1 (fun _ : Fin 1 => 1)
      (sharp_lower_floor_bound psi C) (sharp_upper_floor_bound psi C) := by
  sorry_using [sharp_d_one_floor_bounds_early_prefix_transport_cover,
    negative_strict_nonterminal_chain_cover_length_one]

@[blueprint "lem:sharp-d-one-sylvester-source"
  (statement := /-- Let $\psi$ be the sharp base for $d=1$, and let $C>1$. There exists a
    strictly increasing positive integer sequence $a_n$ such that
    $a_n^{1/\psi^n}\to C$ and the length-one reciprocal series
    $\sum_{n\ge0}1/a_n$ is a rational real number. -/)
  (proof := /-- Let $\beta_n$ and $\gamma_n$ be the lower and upper sharp floor bounds from
    \cref{def:sharp-lower-floor-bound, def:sharp-upper-floor-bound}. The all-ones weight
    vector has positive last weight by \cref{lem:sharp-weights-are-one-fit-general}. The
    admissibility, summability, endpoint separation, and negative-growth hypotheses for
    these length-one intervals are supplied by
    \cref{lem:sharp-d-one-floor-bounds-basic, lem:sharp-d-one-floor-bounds-summable,
    lem:sharp-d-one-floor-bounds-separated, lem:sharp-d-one-floor-condition-diverges}.
    Applying the length-one source interval construction
    \cref{lem:negative-tail-interval-construction} gives a positive sequence inside the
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
  sorry_using [sharp_weights_are_one_fit_general, sharp_d_one_floor_bounds_basic,
    sharp_d_one_floor_bounds_summable, sharp_d_one_floor_bounds_separated,
    sharp_d_one_floor_condition_diverges, negative_tail_interval_construction,
    sharp_d_one_strictify_interval_witness]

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

@[blueprint "lem:sharp-floor-bounds-early-prefix-transport-cover"
  (statement := /-- Let $d\ge2$, let $\psi$ be a sharp base for $d$, and let $C>1$. For
    the all-ones weight vector on $\operatorname{Fin}(d)$ and for the sharp floor bounds
    $\beta_n=\lfloor C^{\psi^n+n^2+1}\rfloor$ and
    $\gamma_n=\lfloor C^{\psi^n+n^2+n+1}\rfloor$, the right-interior strict
    nonterminal edge-control predicate of
    \cref{def:negative-strict-nonterminal-edge-control} holds. -/)
  (proof := /-- Fix a level $N$ above a common threshold supplied by
    \cref{lem:sharp-weights-are-one-fit-general, lem:sharp-floor-bounds-basic,
    lem:sharp-floor-bounds-summable, lem:sharp-floor-bounds-separated,
    lem:sharp-floor-condition-diverges}. Let $u$ and $v$ be positive admissible endpoints
    which differ by one at a right-interior strict nonterminal coordinate $k$ with
    $N<k$ and $k+1<N+d$, and which agree at every other coordinate below $N+d$. The sharp
    floor bounds make every denominator in the relevant level-$N$ partial sums positive
    and comparable to the corresponding lower floor-bound window. Only those summands
    whose length-$d$ window contains $k$ can change. The sharp separation and negative
    condition estimates bound the total change of these summands by the first shifted
    lower all-ones tail, and the summability estimate bounds this first shifted tail by
    the full lower tail at level $N$. This is exactly the quantitative assertion in
    \cref{def:negative-strict-nonterminal-edge-control} for the sharp floor bounds. -/)
  (title := /-- Right-interior strict nonterminal edge control for sharp floor bounds -/)
  (latexEnv := "lemma")]
lemma sharp_floor_bounds_early_prefix_transport_cover
    {d : ℕ} {psi C : ℝ}
    (hd : 2 ≤ d)
    (hpsi : is_sharp_base d psi)
    (hC : 1 < C) :
    negative_strict_nonterminal_edge_control d (fun _ : Fin d => 1)
      (sharp_lower_floor_bound psi C) (sharp_upper_floor_bound psi C) := by
  sorry_using [sharp_weights_are_one_fit_general, sharp_floor_bounds_basic,
    sharp_floor_bounds_summable, sharp_floor_bounds_separated, sharp_floor_condition_diverges]

@[blueprint "lem:sharp-floor-bounds-completion-interval-succ-subset"
  (statement := /-- Let $d\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$, and
    let $\beta,\gamma:\mathbb N\to\mathbb N$ be interval-admissible. If the reciprocal
    lower weighted windows are summable and a positive sequence $a$ satisfies
    $\beta_n\le a_n\le\gamma_n$ for every $n$, then the level-$(N+1)$ negative completion
    interval attached to $a$ is contained in the level-$N$ negative completion interval
    attached to the same sequence. -/)
  (proof := /-- Unfold \cref{def:negative-completion-interval}. The level-$(N+1)$ left
    endpoint is the level-$N$ left endpoint plus the non-negative reciprocal weighted
    window of $a$ at $N+1$. By \cref{def:interval-admissible} and
    \cref{def:weighted-window}, the lower weighted window at $N+1$ is at most the
    corresponding $a$-window, so this added reciprocal is at most the first shifted
    lower-window reciprocal. The summability hypothesis and \cref{def:weighted-tail}
    split the lower tail after $N$ as that first reciprocal plus the lower tail after
    $N+1$. These inequalities give both endpoint inclusions. -/)
  (title := /-- Successive negative completion intervals are nested -/)
  (latexEnv := "lemma")]
lemma sharp_floor_bounds_completion_interval_succ_subset
    {d : ℕ} {w : Fin d → ℕ} {beta gamma a : ℕ → ℕ}
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : ℕ => (weighted_window d w beta n)⁻¹))
    (ha_pos : positive_nat_seq a)
    (ha_bounds : ∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n)
    (N : ℕ) :
    negative_completion_interval d w beta gamma (N + 1) a ⊆
      negative_completion_interval d w beta gamma N a := by
  intro z hz_interval
  have hwin_beta_pos :
      0 < weighted_window d w beta (N + 1) := by
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    have hpos : 0 < (beta (N + 1 + j.val) : ℝ) := by
      exact_mod_cast hadm.1 (N + 1 + j.val)
    exact pow_pos hpos (w j)
  have hwin_a_pos :
      0 < weighted_window d w a (N + 1) := by
    unfold weighted_window
    refine Finset.prod_pos ?_
    intro j hj
    have hpos : 0 < (a (N + 1 + j.val) : ℝ) := by
      exact_mod_cast ha_pos (N + 1 + j.val)
    exact pow_pos hpos (w j)
  have hwin_le :
      weighted_window d w beta (N + 1) ≤ weighted_window d w a (N + 1) := by
    unfold weighted_window
    refine Finset.prod_le_prod ?_ ?_
    · intro j hj
      have hnonneg : 0 ≤ (beta (N + 1 + j.val) : ℝ) := by
        exact_mod_cast Nat.zero_le (beta (N + 1 + j.val))
      exact pow_nonneg hnonneg (w j)
    · intro j hj
      have hnonneg : 0 ≤ (beta (N + 1 + j.val) : ℝ) := by
        exact_mod_cast Nat.zero_le (beta (N + 1 + j.val))
      have hle : (beta (N + 1 + j.val) : ℝ) ≤ (a (N + 1 + j.val) : ℝ) := by
        exact_mod_cast (ha_bounds (N + 1 + j.val)).1
      exact pow_le_pow_left₀ hnonneg hle (w j)
  have hterm_le :
      (1 : ℝ) / weighted_window d w a (N + 1) ≤
        (1 : ℝ) / weighted_window d w beta (N + 1) := by
    rw [one_div, one_div]
    exact (inv_le_inv₀ hwin_a_pos hwin_beta_pos).2 hwin_le
  have hterm_nonneg :
      0 ≤ (1 : ℝ) / weighted_window d w a (N + 1) := by
    exact div_nonneg zero_le_one (le_of_lt hwin_a_pos)
  have hsum_succ :
      (∑ n ∈ Finset.range (N + 1 + 1),
          (1 : ℝ) / weighted_window d w a n) =
        (∑ n ∈ Finset.range (N + 1),
          (1 : ℝ) / weighted_window d w a n) +
          (1 : ℝ) / weighted_window d w a (N + 1) := by
    simpa [Nat.add_assoc] using
      Finset.sum_range_succ (fun n : ℕ => (1 : ℝ) / weighted_window d w a n) (N + 1)
  have htail_split :
      weighted_tail d w beta (fun _ : ℕ => 1) N =
        (1 : ℝ) / weighted_window d w beta (N + 1) +
          weighted_tail d w beta (fun _ : ℕ => 1) (N + 1) := by
    let f : ℕ → ℝ := fun m : ℕ =>
      (1 : ℝ) / weighted_window d w beta (N + 1 + m)
    have hsum_one : Summable (fun n : ℕ => (1 : ℝ) / weighted_window d w beta n) := by
      simpa [one_div] using hsum
    have hf : Summable f := by
      have hinj : Function.Injective (fun m : ℕ => N + 1 + m) := by
        intro x y hxy
        exact Nat.add_left_cancel hxy
      simpa [f, Function.comp_def, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        hsum_one.comp_injective hinj
    have hsplit :
        (∑' m : ℕ, f m) =
          (∑ m ∈ Finset.range 1, f m) + ∑' m : ℕ, f (m + 1) := by
      simpa using (hf.sum_add_tsum_nat_add 1).symm
    simpa [weighted_tail, f, Finset.sum_range_one, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc] using hsplit
  rw [negative_completion_interval] at hz_interval ⊢
  constructor
  · have hleft :
        (∑ n ∈ Finset.range (N + 1),
            (1 : ℝ) / weighted_window d w a n) ≤
          (∑ n ∈ Finset.range (N + 1 + 1),
            (1 : ℝ) / weighted_window d w a n) := by
      rw [hsum_succ]
      exact le_add_of_nonneg_right hterm_nonneg
    exact hleft.trans hz_interval.1
  · have hupper :
        (∑ n ∈ Finset.range (N + 1 + 1),
            (1 : ℝ) / weighted_window d w a n) +
            weighted_tail d w beta (fun _ : ℕ => 1) (N + 1) ≤
          (∑ n ∈ Finset.range (N + 1),
            (1 : ℝ) / weighted_window d w a n) +
            weighted_tail d w beta (fun _ : ℕ => 1) N := by
      rw [hsum_succ, htail_split]
      linarith
    exact hz_interval.2.trans hupper

@[blueprint "lem:sharp-floor-bounds-completion-interval-level-mono"
  (statement := /-- Under the same admissibility and summability hypotheses, if
    $N\le M$ and $a$ is positive with $\beta_n\le a_n\le\gamma_n$ for every $n$, then
    the level-$M$ negative completion interval attached to $a$ is contained in the
    level-$N$ negative completion interval attached to $a$. -/)
  (proof := /-- Iterate
    \cref{lem:sharp-floor-bounds-completion-interval-succ-subset} along the chain of
    levels from $N$ to $M$. The case $M=N$ is immediate, and the successor step composes
    the previous containment with the one-step containment from level $m+1$ to level
    $m$. -/)
  (title := /-- Higher negative completion intervals lie inside lower ones -/)
  (latexEnv := "lemma")]
lemma sharp_floor_bounds_completion_interval_level_mono
    {d : ℕ} {w : Fin d → ℕ} {beta gamma a : ℕ → ℕ}
    (hadm : interval_admissible beta gamma)
    (hsum : Summable (fun n : ℕ => (weighted_window d w beta n)⁻¹))
    (ha_pos : positive_nat_seq a)
    (ha_bounds : ∀ n : ℕ, beta n ≤ a n ∧ a n ≤ gamma n)
    {N M : ℕ}
    (hNM : N ≤ M) :
    negative_completion_interval d w beta gamma M a ⊆
      negative_completion_interval d w beta gamma N a := by
  induction hNM with
  | refl =>
      intro z hz
      exact hz
  | step hNM ih =>
      intro z hz
      exact ih (sharp_floor_bounds_completion_interval_succ_subset
        (d := d) (w := w) (beta := beta) (gamma := gamma) (a := a)
        hadm hsum ha_pos ha_bounds _ hz)

@[blueprint "lem:sharp-floor-bounds-completion-interval-overlap-of-agree-below"
  (statement := /-- Let $d\in\mathbb N$, let $w:\operatorname{Fin}(d)\to\mathbb N$, and
    let $\beta$ be positive. If two sequences agree at every coordinate below $N+d$,
    then their level-$N$ negative completion intervals have a common point. -/)
  (proof := /-- For every summation index $n\le N$, the corresponding length-$d$ window
    lies below $N+d$. Hence \cref{lem:negative-window-eq-of-agree-below} identifies the
    two finite left endpoints in \cref{def:negative-completion-interval}. Positivity of
    $\beta$ and \cref{def:weighted-window} make the lower tail in \cref{def:weighted-tail}
    non-negative, so the common left endpoint lies in both closed intervals. -/)
  (title := /-- Equal prefixes give overlapping negative completion intervals -/)
  (latexEnv := "lemma")]
lemma sharp_floor_bounds_completion_interval_overlap_of_agree_below
    {d : ℕ} {w : Fin d → ℕ} {beta gamma u v : ℕ → ℕ}
    (hbeta_pos : positive_nat_seq beta)
    (N : ℕ)
    (hagree : ∀ n : ℕ, n < N + d → u n = v n) :
    ∃ t : ℝ,
      (negative_completion_interval d w beta gamma N u) t ∧
      (negative_completion_interval d w beta gamma N v) t := by
  have htail_nonneg : 0 ≤ weighted_tail d w beta (fun _ : ℕ => 1) N := by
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
  have hsum_eq :
      (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w u n) =
        (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w v n) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnlt : n < N + 1 := by
      simpa [Finset.mem_range] using hn
    have hnle : n + d ≤ N + d := by
      omega
    have hwin := negative_window_eq_of_agree_below
      (d := d) (w := w) (u := u) (v := v) (N := N + d) (n := n)
      hagree hnle
    rw [hwin]
  refine ⟨∑ n ∈ Finset.range (N + 1), (1 : ℝ) / weighted_window d w u n, ?_, ?_⟩
  · rw [negative_completion_interval]
    exact ⟨le_rfl, by linarith⟩
  · rw [negative_completion_interval]
    constructor
    · rw [← hsum_eq]
    · rw [← hsum_eq]
      linarith

@[blueprint "lem:sharp-floor-bounds-strict-nonterminal-chain-cover-core"
  (statement := /-- Let $d\ge2$, let $\psi$ be a sharp base for $d$, and let $C>1$. For
    the all-ones weight vector on $\operatorname{Fin}(d)$ and for the sharp floor bounds
    $\beta_n=\lfloor C^{\psi^n+n^2+1}\rfloor$ and
    $\gamma_n=\lfloor C^{\psi^n+n^2+n+1}\rfloor$, the boundary-inclusive strict
    nonterminal chain-cover property of
    \cref{def:negative-strict-nonterminal-chain-cover} holds. -/)
  (proof := /-- Choose a common threshold for the sharp admissibility and growth
    estimates supplied by
    \cref{lem:sharp-weights-are-one-fit-general, lem:sharp-floor-bounds-basic,
    lem:sharp-floor-bounds-summable, lem:sharp-floor-bounds-separated,
    lem:sharp-floor-condition-diverges}, for the right-interior edge control of
    \cref{lem:sharp-floor-bounds-early-prefix-transport-cover}, and for the terminal
    overlap theorem \cref{lem:negative-adjacent-grid-completion-overlap}. Fix
    $N$ above this threshold and positive admissible endpoints $u$ and $v$ which differ
    by one at a coordinate $k$ with $N\le k$ and $k+1<N+d$, and which agree below
    $N+d$ away from $k$. If $N<k$, then
    \cref{lem:negative-nonterminal-transport-overlap-bridge} applied to the
    right-interior edge-control input gives the required finite overlap chain. It remains
    to treat the boundary case $k=N$. In that case move the unit discrepancy from the
    boundary coordinate into the right-interior part of the completion band by a finite
    sequence of admissible compensating terminal moves. Each terminal move has overlapping
    level-$N$ completion intervals by
    \cref{lem:negative-adjacent-grid-completion-overlap}, and each right-interior
    compensating move is covered by
    \cref{lem:negative-nonterminal-transport-overlap-bridge}. Concatenating these finite
    chains gives a chain from $u$ to $v$ whose vertices remain between the sharp lower and
    upper floor bounds and whose consecutive level-$N$ completion intervals intersect.
    These alternatives prove the full boundary-inclusive predicate of
    \cref{def:negative-strict-nonterminal-chain-cover}. -/)
  (title := /-- Boundary-inclusive strict nonterminal chain cover for sharp floor bounds -/)
  (latexEnv := "lemma")]
lemma sharp_floor_bounds_strict_nonterminal_chain_cover_core
    {d : ℕ} {psi C : ℝ}
    (hd : 2 ≤ d)
    (hpsi : is_sharp_base d psi)
    (hC : 1 < C) :
    negative_strict_nonterminal_chain_cover d (fun _ : Fin d => 1)
      (sharp_lower_floor_bound psi C) (sharp_upper_floor_bound psi C) := by
  sorry_using [sharp_weights_are_one_fit_general, sharp_floor_bounds_basic,
    sharp_floor_bounds_summable, sharp_floor_bounds_separated, sharp_floor_condition_diverges,
    sharp_floor_bounds_early_prefix_transport_cover, negative_nonterminal_transport_overlap_bridge,
    negative_adjacent_grid_completion_overlap]

@[blueprint "lem:sharp-floor-bounds-strict-nonterminal-chain-cover"
  (statement := /-- Let $d\ge2$, let $\psi$ be a sharp base for $d$, and let $C>1$. For
    the all-ones weight vector on $\operatorname{Fin}(d)$ and for the sharp floor bounds
    $\beta_n=\lfloor C^{\psi^n+n^2+1}\rfloor$ and
    $\gamma_n=\lfloor C^{\psi^n+n^2+n+1}\rfloor$, the strict nonterminal chain-cover
    property of \cref{def:negative-strict-nonterminal-chain-cover} holds. -/)
  (proof := /-- Apply \cref{lem:sharp-floor-bounds-strict-nonterminal-chain-cover-core}. That
    lemma is stated with the same hypotheses $d\ge2$, $\psi$ a sharp base for $d$, and
    $C>1$, and its conclusion is exactly the strict nonterminal chain-cover property for
    the all-ones weight vector and the sharp lower and upper floor bounds. -/)
  (title := /-- Strict nonterminal chain cover for the sharp floor bounds -/)
  (latexEnv := "lemma")]
lemma sharp_floor_bounds_strict_nonterminal_chain_cover
    {d : ℕ} {psi C : ℝ}
    (hd : 2 ≤ d)
    (hpsi : is_sharp_base d psi)
    (hC : 1 < C) :
    negative_strict_nonterminal_chain_cover d (fun _ : Fin d => 1)
      (sharp_lower_floor_bound psi C) (sharp_upper_floor_bound psi C) := by
  sorry_using [sharp_floor_bounds_strict_nonterminal_chain_cover_core]

@[blueprint "lem:sharp-floor-bounds-early-prefix-chain-cover"
  (statement := /-- Let $d\ge2$, let $\psi$ be a sharp base for $d$, and let $C>1$. For
    the all-ones weight vector on $\operatorname{Fin}(d)$ and for the sharp floor bounds
    $\beta_n=\lfloor C^{\psi^n+n^2+1}\rfloor$ and
    $\gamma_n=\lfloor C^{\psi^n+n^2+n+1}\rfloor$, the strict moving-band chain-cover
    property of \cref{def:negative-strict-nonterminal-chain-cover} holds. -/)
  (proof := /-- This is exactly the strict nonterminal chain-cover statement supplied by
    \cref{lem:sharp-floor-bounds-strict-nonterminal-chain-cover} for the sharp lower and
    upper floor bounds with the all-ones weight vector. -/)
  (title := /-- Sharp floor bounds have the moving-band chain cover -/)
  (latexEnv := "lemma")]
lemma sharp_floor_bounds_early_prefix_chain_cover
    {d : ℕ} {psi C : ℝ}
    (hd : 2 ≤ d)
    (hpsi : is_sharp_base d psi)
    (hC : 1 < C) :
    negative_strict_nonterminal_chain_cover d (fun _ : Fin d => 1)
      (sharp_lower_floor_bound psi C) (sharp_upper_floor_bound psi C) := by
  sorry_using [sharp_floor_bounds_strict_nonterminal_chain_cover]

@[blueprint "lem:sharp-floor-bounds-tail-interval-source"
  (statement := /-- Let $d\ge2$, let $\psi$ be a sharp base for $d$, and let $C>1$. For
    the all-ones weight vector and the sharp floor bounds
    $\beta_n=\lfloor C^{\psi^n+n^2+1}\rfloor$ and
    $\gamma_n=\lfloor C^{\psi^n+n^2+n+1}\rfloor$, there exists a positive integer
    sequence $a_n\in[\beta_n,\gamma_n]$ for every $n$ such that the all-ones weighted
    series is a rational real number. -/)
  (proof := /-- The all-ones weight vector has positive last weight by
    \cref{lem:sharp-weights-are-one-fit-general}. The sharp floor-bound lemmas
    \cref{lem:sharp-floor-bounds-basic, lem:sharp-floor-bounds-summable,
    lem:sharp-floor-bounds-separated, lem:sharp-floor-condition-diverges} give exactly the
    interval admissibility, reciprocal lower-window summability, endpoint separation, and
    negative-condition divergence required by the source negative construction. Applying
    \cref{lem:negative-one-step-interval-construction} with these data gives a positive
    sequence lying between the sharp lower and upper floor bounds at every coordinate, and
    its all-ones weighted series is rational. This is precisely the asserted tail interval
    source statement. -/)
  (title := /-- Tail interval source for sharp floor bounds -/)
  (latexEnv := "lemma")]
lemma sharp_floor_bounds_tail_interval_source
    {d : ℕ} {psi C : ℝ}
    (hd : 2 ≤ d)
    (hpsi : is_sharp_base d psi)
    (hC : 1 < C) :
    ∃ a : ℕ → ℕ,
      positive_nat_seq a ∧
      (∀ n : ℕ,
        sharp_lower_floor_bound psi C n ≤ a n ∧
          a n ≤ sharp_upper_floor_bound psi C n) ∧
      rational_real (weighted_series d (fun _ : Fin d => 1) a (fun _ : ℕ => 1)) := by
  sorry_using [sharp_weights_are_one_fit_general, sharp_floor_bounds_basic,
    sharp_floor_bounds_summable, sharp_floor_bounds_separated, sharp_floor_condition_diverges,
    negative_one_step_interval_construction]

@[blueprint "lem:sharp-rationality-d-ge-two-construction"
  (statement := /-- For $d\ge2$, the interval construction gives a strictly increasing
    positive integer sequence with normalized growth limit $C$ and rational unweighted window
    sum. -/)
  (proof := /-- The sharp tail interval source
    \cref{lem:sharp-floor-bounds-tail-interval-source} gives a positive sequence inside
    the sharp lower and upper floor bounds whose all-ones weighted series is rational. The
    normalized growth limit of every sequence inside those sharp bounds is $C$ by
    \cref{lem:sharp-floor-normalized-squeeze}. Modify only a finite initial block to make
    the sequence strictly increasing while leaving the tail unchanged; this finite change
    does not alter the normalized limit and preserves rationality of the all-ones weighted
    series by \cref{lem:finite-prefix-modification-preserves-rationality}. Finally,
    \cref{lem:weighted-series-ones-eq-unweighted} identifies the all-ones weighted series
    with the unweighted window sum. -/)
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
  sorry_using [sharp_floor_bounds_tail_interval_source, sharp_floor_normalized_squeeze,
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
  sorry_using [golden_sharp_base, original_liminf_implies_sharp_growth,
    erdos1051_sharp_irrationality]
