import Mathlib
import Architect

set_option linter.all false
set_option maxHeartbeats 0

/-! ## Polynomials $P_{\mathbf{w}}$ and $\widetilde{P}_{\mathbf{w}}$ -/

@[blueprint "def:P-w"
  (statement := /-- For a positive integer $d$ and a tuple of non-negative integers
    $\mathbf{w} = (w_0, w_1, \dots, w_{d-1}) : \mathbb{N} \to \mathbb{N}$, set
    $W \coloneq \max\{w_0, \dots, w_{d-1}\}$ and define the real polynomial
    \[
      P_{\mathbf{w}}(x) \coloneq (x-1)\sum_{j=0}^{d-1} w_j x^j - W x^{d-1}.
    \]
    By convention, when $d = 0$ the empty sum and supremum yield $W = 0$ and
    $P_{\mathbf{w}}(x) = 0$, so the definition is total. -/)
  (title := /-- The polynomial $P_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def P_w (d : ℕ) (w : ℕ → ℕ) (x : ℝ) : ℝ :=
  let W : ℕ := (Finset.range d).sup w
  (x - 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * x ^ j) - (W : ℝ) * x ^ (d - 1)

@[blueprint "def:P-tilde-w"
  (statement := /-- For a positive integer $d$ and a tuple of non-negative integers
    $\mathbf{w} = (w_0, w_1, \dots, w_{d-1})$, define the real polynomial
    \[
      \widetilde{P}_{\mathbf{w}}(x) \coloneq (x-1)\sum_{j=0}^{d-1} w_j x^j - x^{d-1}.
    \]
    The polynomial $\widetilde{P}_{\mathbf{w}}$ differs from $P_{\mathbf{w}}$ only in that
    the leading subtracted coefficient $W$ is replaced by $1$. -/)
  (title := /-- The polynomial $\widetilde{P}_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def P_tilde_w (d : ℕ) (w : ℕ → ℕ) (x : ℝ) : ℝ :=
  (x - 1) * (∑ j ∈ Finset.range d, (w j : ℝ) * x ^ j) - x ^ (d - 1)

/-! ## Constants $\psi_d$, $c_{\mathbf{w}}$, and $\tilde{c}_{\mathbf{w}}$ -/

@[blueprint "def:psi-d"
  (statement := /-- For a positive integer $d$, define $\psi_d$ to be the unique real number
    strictly greater than $1$ satisfying $\psi_d^{\,d} = \psi_d^{\,d-1} + 1$, when such a number
    exists; otherwise set $\psi_d \coloneq 0$. The existence and properties of this real number
    for $d \ge 1$ are recorded in \cref{lem:psi-spec}. -/)
  (title := /-- The constant $\psi_d$ -/)
  (latexEnv := "definition")]
noncomputable def psi_d (d : ℕ) : ℝ :=
  letI : Decidable (∃ x : ℝ, 1 < x ∧ x ^ d = x ^ (d - 1) + 1) := Classical.dec _
  if h : ∃ x : ℝ, 1 < x ∧ x ^ d = x ^ (d - 1) + 1 then Classical.choose h else 0

@[blueprint "def:c-w"
  (statement := /-- For a positive integer $d$ and a tuple of non-negative integers
    $\mathbf{w} = (w_0, \dots, w_{d-1})$ with $w_{d-1} \ge 1$, define $c_{\mathbf{w}}$ to be
    the unique real number strictly greater than $1$ satisfying $P_{\mathbf{w}}(c_{\mathbf{w}}) = 0$,
    when such a number exists; otherwise set $c_{\mathbf{w}} \coloneq 0$. The existence and
    properties of this real number under the standing hypotheses on $\mathbf{w}$ are recorded
    in \cref{lem:c-w-spec}. -/)
  (title := /-- The constant $c_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def c_w (d : ℕ) (w : ℕ → ℕ) : ℝ :=
  letI : Decidable (∃ x : ℝ, 1 < x ∧ P_w d w x = 0) := Classical.dec _
  if h : ∃ x : ℝ, 1 < x ∧ P_w d w x = 0 then Classical.choose h else 0

@[blueprint "def:c-tilde-w"
  (statement := /-- For a positive integer $d$ and a tuple of non-negative integers
    $\mathbf{w} = (w_0, \dots, w_{d-1})$ with $w_{d-1} \ge 1$, define $\tilde{c}_{\mathbf{w}}$ to
    be the largest real number strictly greater than $1$ that is a root of
    $\widetilde{P}_{\mathbf{w}}$, when such a number exists; otherwise set
    $\tilde{c}_{\mathbf{w}} \coloneq 0$. The existence of this largest positive root under
    the standing hypotheses on $\mathbf{w}$ is recorded in \cref{lem:c-tilde-w-spec}. -/)
  (title := /-- The constant $\tilde{c}_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def c_tilde_w (d : ℕ) (w : ℕ → ℕ) : ℝ :=
  letI : Decidable (∃ x : ℝ, 1 < x ∧ P_tilde_w d w x = 0 ∧
      (∀ y : ℝ, 0 < y → P_tilde_w d w y = 0 → y ≤ x)) := Classical.dec _
  if h : ∃ x : ℝ, 1 < x ∧ P_tilde_w d w x = 0 ∧
      (∀ y : ℝ, 0 < y → P_tilde_w d w y = 0 → y ≤ x) then
    Classical.choose h
  else 0

/-! ## The series $S_{\mathbf{w}}$ -/

@[blueprint "def:S-w-seq"
  (statement := /-- For a positive integer $d$, a tuple of non-negative integers
    $\mathbf{w} = (w_0, \dots, w_{d-1})$, and sequences $a, b : \mathbb{N} \to \mathbb{N}$,
    define the real-valued series
    \[
      S_{\mathbf{w}}(\{a_n\}_{n \ge 0}, \{b_n\}_{n \ge 0})
        \coloneq \sum_{n=0}^\infty \frac{b_n}{a_{n}^{w_0}\, a_{n+1}^{w_1}\,\cdots\, a_{n+d-1}^{w_{d-1}}}.
    \]
    Here the indexing is $0$-based; the $n$-th term involves $a_n, a_{n+1}, \dots, a_{n+d-1}$.
    If the underlying series fails to be summable, the value defaults to $0$ via Mathlib's
    convention for unsummable `tsum`s. -/)
  (title := /-- The series $S_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def S_w_seq (d : ℕ) (w : ℕ → ℕ) (a b : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (b n : ℝ) / (∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)

/-! ## Existence and properties of the constants -/

@[blueprint "lem:psi-spec"
  (statement := /-- For every positive integer $d$, the constant $\psi_d$ defined in
    \cref{def:psi-d} satisfies $\psi_d > 1$ and $\psi_d^{\,d} = \psi_d^{\,d-1} + 1$.
    Moreover, $\psi_d$ is the unique real number greater than $1$ with this property. -/)
  (proof := /-- Existence is shown by considering the continuous function
    $f(x) \coloneq x^d - x^{d-1} - 1$ on $[1, \infty)$. We compute $f(1) = -1 < 0$ and
    $f(x) \to \infty$ as $x \to \infty$ (since $d \ge 1$ implies the leading term $x^d$
    dominates), so by the intermediate value theorem there exists $x_0 > 1$ with $f(x_0) = 0$.
    Uniqueness follows because $f'(x) = d x^{d-1} - (d-1) x^{d-2} = x^{d-2}(d x - (d - 1))$,
    which is positive on $(1, \infty)$ since $d x - (d-1) > d - (d-1) = 1 > 0$; therefore $f$
    is strictly increasing on $(1, \infty)$ and has at most one root there. The defining
    formula in \cref{def:psi-d} therefore singles out this unique value via Classical choice,
    so all the asserted properties hold for $\psi_d$. -/)
  (title := /-- Existence and characterization of $\psi_d$ -/)
  (latexEnv := "lemma")]
lemma psi_spec (d : ℕ) (hd : 1 ≤ d) :
    1 < psi_d d ∧ (psi_d d) ^ d = (psi_d d) ^ (d - 1) + 1 ∧
    (∀ y : ℝ, 1 < y → y ^ d = y ^ (d - 1) + 1 → y = psi_d d) := by
  sorry

@[blueprint "lem:c-w-spec"
  (statement := /-- Let $d$ be a positive integer and $\mathbf{w} = (w_0, \dots, w_{d-1})$
    a tuple of non-negative integers with $w_{d-1} \ge 1$. Then the constant
    $c_{\mathbf{w}}$ defined in \cref{def:c-w} satisfies $c_{\mathbf{w}} > 1$ and
    $P_{\mathbf{w}}(c_{\mathbf{w}}) = 0$. Moreover, $c_{\mathbf{w}}$ is the unique
    positive real number satisfying $P_{\mathbf{w}} = 0$. -/)
  (proof := /-- Note first that $P_{\mathbf{w}}$ is negative on $(0, 1]$: indeed for
    $0 < x \le 1$ each summand $w_j x^j$ is non-negative, the leading $(x-1) \le 0$ factor
    makes the first product $\le 0$, and subtracting the strictly positive $W x^{d-1}$
    (since $W \ge w_{d-1} \ge 1$ and $x > 0$) yields $P_{\mathbf{w}}(x) < 0$. To analyse
    $P_{\mathbf{w}}$ on $(1, \infty)$, write
    \[
      P_{\mathbf{w}}(x) = (x-1) Q(x) - W, \qquad
      Q(x) \coloneq w_{d-1} x^{d-1} - \sum_{j=0}^{d-2}(W - w_j) x^j.
    \]
    Applying Descartes' rule of signs to $Q$ shows $P_{\mathbf{w}}$ has precisely one root
    in $(1, \infty)$, and the analysis of the previous paragraph shows none in $(0, 1]$.
    Hence existence and uniqueness of a positive root $> 1$ holds, and \cref{def:c-w}
    selects it via Classical choice, yielding the asserted properties. -/)
  (title := /-- Existence and uniqueness of $c_{\mathbf{w}}$ -/)
  (latexEnv := "lemma")]
lemma c_w_spec (d : ℕ) (w : ℕ → ℕ) (hd : 1 ≤ d) (hw : 1 ≤ w (d - 1)) :
    1 < c_w d w ∧ P_w d w (c_w d w) = 0 ∧
    (∀ y : ℝ, 0 < y → P_w d w y = 0 → y = c_w d w) := by
  sorry

@[blueprint "lem:c-tilde-w-spec"
  (statement := /-- Let $d$ be a positive integer and $\mathbf{w} = (w_0, \dots, w_{d-1})$
    a tuple of non-negative integers with $w_{d-1} \ge 1$. Then the constant
    $\tilde{c}_{\mathbf{w}}$ defined in \cref{def:c-tilde-w} satisfies
    $\tilde{c}_{\mathbf{w}} > 1$ and $\widetilde{P}_{\mathbf{w}}(\tilde{c}_{\mathbf{w}}) = 0$;
    moreover, every positive real root $y > 0$ of $\widetilde{P}_{\mathbf{w}}$ satisfies
    $y \le \tilde{c}_{\mathbf{w}}$. -/)
  (proof := /-- The polynomial $\widetilde{P}_{\mathbf{w}}$ has degree $d$ and is therefore
    a polynomial in the usual sense, so its set of real roots is finite. We have
    $\widetilde{P}_{\mathbf{w}}(1) = -1 < 0$ and $\widetilde{P}_{\mathbf{w}}(x) \to \infty$ as
    $x \to \infty$ (its leading coefficient is the positive integer $w_{d-1} \ge 1$); by the
    intermediate value theorem there is at least one real root in $(1, \infty)$. Among the
    finitely many such roots, the largest one exists; call it $\tilde{c}_{\mathbf{w}}$. The
    formula in \cref{def:c-tilde-w} selects this value via Classical choice, yielding the
    asserted properties. -/)
  (title := /-- Existence of the largest positive root $\tilde{c}_{\mathbf{w}}$ -/)
  (latexEnv := "lemma")]
lemma c_tilde_w_spec (d : ℕ) (w : ℕ → ℕ) (hd : 1 ≤ d) (hw : 1 ≤ w (d - 1)) :
    1 < c_tilde_w d w ∧ P_tilde_w d w (c_tilde_w d w) = 0 ∧
    (∀ y : ℝ, 0 < y → P_tilde_w d w y = 0 → y ≤ c_tilde_w d w) := by
  sorry

@[blueprint "lem:psi-eq-c-w-and-c-tilde-w-of-ones"
  (statement := /-- For every positive integer $d$, when the weight tuple is the constant tuple
    $\mathbf{w}_0 = (1, 1, \dots, 1)$ of length $d$ (so $W = 1$), the constants
    $c_{\mathbf{w}_0}$ and $\tilde{c}_{\mathbf{w}_0}$ both coincide with $\psi_d$. -/)
  (proof := /-- When $w_j = 1$ for every $j \in \{0, \dots, d-1\}$, we have
    $W = \max_j w_j = 1$, and consequently
    \[
      P_{\mathbf{w}_0}(x) = (x-1) \sum_{j=0}^{d-1} x^j - x^{d-1}
        = (x^d - 1) - x^{d-1} = x^d - x^{d-1} - 1,
    \]
    using the geometric identity $(x-1)(1 + x + \dots + x^{d-1}) = x^d - 1$. The same
    computation gives $\widetilde{P}_{\mathbf{w}_0}(x) = x^d - x^{d-1} - 1$. Hence both
    polynomials have $\psi_d > 1$ as a root, by the equation
    $\psi_d^{\,d} = \psi_d^{\,d-1} + 1$ supplied by \cref{lem:psi-spec}. By the uniqueness
    of $c_{\mathbf{w}_0}$ as the unique positive root of $P_{\mathbf{w}_0}$ from
    \cref{lem:c-w-spec}, we conclude $c_{\mathbf{w}_0} = \psi_d$. By the largest-positive-root
    property of $\tilde{c}_{\mathbf{w}_0}$ from \cref{lem:c-tilde-w-spec} together with
    uniqueness of $\psi_d$ from \cref{lem:psi-spec} (applied to verify that $\psi_d$ is the
    only root of $x^d - x^{d-1} - 1$ that exceeds $1$, while there are no positive roots in
    $(0,1]$ since $\widetilde{P}_{\mathbf{w}_0}(x) \le -1 < 0$ for such $x$), we similarly
    obtain $\tilde{c}_{\mathbf{w}_0} = \psi_d$. -/)
  (title := /-- $c_{\mathbf{w}}$ and $\tilde{c}_{\mathbf{w}}$ both equal $\psi_d$ when $\mathbf{w} = (1, \dots, 1)$ -/)
  (latexEnv := "lemma")]
lemma psi_eq_c_w_and_c_tilde_w_of_ones (d : ℕ) (hd : 1 ≤ d) :
    c_w d (fun _ => 1) = psi_d d ∧ c_tilde_w d (fun _ => 1) = psi_d d := by
  sorry_using [psi_spec, c_w_spec, c_tilde_w_spec]

/-! ## Reduction lemmas for growth conditions -/

@[blueprint "lem:lim-rapid-implies-poly-bound"
  (statement := /-- Let $\{a_n\}_{n=0}^\infty$ be a sequence of positive real numbers and let
    $c > 1$ be a real number. If $\lim_{n \to \infty} a_n^{1/c^n} = \infty$, then for every
    real $\tau > 0$ there exists $N_0 \in \mathbb{N}$ such that $a_n \ge n^{1+\tau}$ for all
    $n \ge N_0$. -/)
  (proof := /-- Fix $\tau > 0$. The hypothesis gives, for every $K > 0$, a threshold
    $N(K)$ such that $a_n^{1/c^n} \ge K$ for all $n \ge N(K)$, equivalently
    $\log a_n \ge (\log K)\, c^n$ for all $n \ge N(K)$. Choose $K \coloneq e$, so that
    $\log a_n \ge c^n$ for $n \ge N(e)$. Since $c > 1$, the function $c^n$ grows faster
    than any polynomial; in particular, the elementary asymptotic $c^n / ((1+\tau) \log n)
    \to \infty$ as $n \to \infty$ ensures $c^n \ge (1+\tau) \log n$ for all sufficiently
    large $n$. Combining the two estimates, $\log a_n \ge (1+\tau) \log n$ for all
    sufficiently large $n$, i.e., $a_n \ge n^{1+\tau}$. Take $N_0$ to be the resulting
    threshold. -/)
  (title := /-- Rapid growth at base $c$ implies polynomial lower bound -/)
  (latexEnv := "lemma")]
lemma lim_rapid_implies_poly_bound (a : ℕ → ℝ) (c : ℝ) (hc : 1 < c)
    (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Filter.Tendsto (fun n => (a n) ^ (1 / c ^ n)) Filter.atTop Filter.atTop)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (n : ℝ) ^ (1 + τ) ≤ a n := by
  sorry

@[blueprint "lem:liminf-rapid-implies-lim-rapid"
  (statement := /-- Let $\{a_n\}_{n=0}^\infty$ be a sequence of positive reals and let
    $b > \theta > 1$ be real numbers. If $\liminf_{n \to \infty} a_n^{1/b^n} > 1$, then
    $\lim_{n \to \infty} a_n^{1/\theta^n} = \infty$. -/)
  (proof := /-- Pick $\rho > 1$ with $1 < \rho < \liminf_{n \to \infty} a_n^{1/b^n}$.
    By the definition of $\liminf$, there exists $N_0$ such that $a_n^{1/b^n} \ge \rho$
    for all $n \ge N_0$, equivalently $\log a_n \ge (\log \rho)\, b^n$. Then
    $a_n^{1/\theta^n} = \exp((\log a_n)/\theta^n) \ge \exp((\log \rho)\, (b/\theta)^n)$.
    Since $b > \theta$ we have $b/\theta > 1$, so $(b/\theta)^n \to \infty$, and hence
    $a_n^{1/\theta^n} \to \infty$ as $n \to \infty$. -/)
  (title := /-- $\liminf > 1$ at base $b$ implies $\lim = \infty$ at slower base $\theta$ -/)
  (latexEnv := "lemma")]
lemma liminf_rapid_implies_lim_rapid (a : ℕ → ℝ) (b θ : ℝ)
    (hθ : 1 < θ) (hbθ : θ < b)
    (ha_pos : ∀ n, 0 < a n)
    (ha_liminf : 1 < Filter.liminf (fun n => (a n) ^ (1 / b ^ n)) Filter.atTop) :
    Filter.Tendsto (fun n => (a n) ^ (1 / θ ^ n)) Filter.atTop Filter.atTop := by
  sorry

/-! ## Foundational lemmas: Mahler's irrationality criterion and Borel's peak lemma -/

@[blueprint "lem:mahler-criterion"
  (statement := /-- (Mahler's irrationality criterion.) Let $\{z_n\}_{n=0}^\infty$ be a
    sequence of non-negative rational numbers such that $z_n > 0$ for infinitely many $n$
    and the series $\sum_{n=0}^\infty z_n$ converges to a real number $S$. Let
    $\{D_N\}_{N=0}^\infty$ be a sequence of positive integers such that
    $D_N \sum_{n=0}^{N-1} z_n$ is an integer for every $N$. If, for every real $\varepsilon > 0$,
    there exists $N \in \mathbb{N}$ with
    \[
      D_N \cdot \Bigl(S - \sum_{n=0}^{N-1} z_n\Bigr) < \varepsilon,
    \]
    then $S$ is irrational. -/)
  (proof := /-- Suppose for contradiction that $S = p/q$ in lowest terms, with $q$ a positive
    integer. For every $N$, the quantity $D_N(S - \sum_{n=0}^{N-1} z_n)$ is the difference of
    a positive rational with denominator dividing $q$ (it is $p D_N / q$ minus an integer by
    hypothesis, and overall it is positive because $z_n \ge 0$ and $z_n > 0$ for infinitely
    many $n$, so the partial sum is strictly less than $S$). Hence each value
    $D_N(S - \sum_{n=0}^{N-1} z_n)$ lies in $\{k/q : k \in \mathbb{Z}_{>0}\}$ and is
    therefore at least $1/q > 0$. This contradicts the assumption that for every
    $\varepsilon > 0$ some $N$ produces a value below $\varepsilon$, by choosing
    $\varepsilon = 1/(2q)$. -/)
  (title := /-- Mahler's irrationality criterion -/)
  (latexEnv := "lemma")]
lemma mahler_criterion (z : ℕ → ℚ) (hz_nonneg : ∀ n, 0 ≤ z n)
    (D : ℕ → ℕ) (hD_pos : ∀ N, 0 < D N)
    (S : ℝ) (hS_eq : HasSum (fun n => (z n : ℝ)) S)
    (hzpos_inf : Set.Infinite {n : ℕ | 0 < z n})
    (hint : ∀ N : ℕ, ∃ k : ℤ,
        (D N : ℝ) * (∑ n ∈ Finset.range N, (z n : ℝ)) = (k : ℝ))
    (htail : ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, (D N : ℝ) * (S - ∑ n ∈ Finset.range N, (z n : ℝ)) < ε) :
    Irrational S := by
  sorry

@[blueprint "lem:borel-peak"
  (statement := /-- (Borel's peak lemma.) Let $\{\delta_n\}_{n=0}^\infty$ and
    $\{\mu_n\}_{n=0}^\infty$ be sequences of strictly positive reals such that $\delta$ is
    summable and $\limsup_{n \to \infty} \mu_n = \infty$. Then the set of \emph{peak indices}
    \[
      \mathcal{P} \coloneq \bigl\{m \in \mathbb{N} \,:\, \mu_{m+1} > (1+\delta_m) \mu_k
        \text{ for all } k \in \{0, 1, \dots, m\}\bigr\}
    \]
    is infinite. -/)
  (proof := /-- Suppose for contradiction that $\mathcal{P}$ is finite, with largest element
    $n_0 \in \mathbb{N}$ (or $\mathcal P = \emptyset$, in which case set $n_0 = -1$ and take
    the bound below to start at $n_0 + 1 = 0$). Then for every $n \ge n_0 + 1$, the failure of
    the peak condition at $m = n$ gives some $k \le n$ with
    $\mu_{n+1} \le (1 + \delta_n) \mu_k \le (1 + \delta_n) \max_{j \le n} \mu_j$, so
    $\max_{j \le n+1} \mu_j \le (1 + \delta_n) \max_{j \le n} \mu_j$. Iterating from index
    $n_0 + 1$ upward gives $\max_{j \le n+1} \mu_j \le \max_{j \le n_0 + 1} \mu_j
    \cdot \prod_{k=n_0+1}^n (1 + \delta_k) \le \max_{j \le n_0 + 1} \mu_j \cdot
    \prod_{k=0}^\infty (1 + \delta_k)$. The infinite product is bounded above by
    $\exp(\sum_k \delta_k)$, which is finite by summability of $\delta$. Hence the sequence
    $\mu$ is bounded above, contradicting $\limsup \mu_n = \infty$. -/)
  (title := /-- Borel's peak lemma -/)
  (latexEnv := "lemma")]
lemma borel_peak (δ μ : ℕ → ℝ)
    (hδ_pos : ∀ n, 0 < δ n)
    (hμ_pos : ∀ n, 0 < μ n)
    (hδ_summable : Summable δ)
    (hμ_unbounded : ∀ M : ℝ, ∃ᶠ n in Filter.atTop, M < μ n) :
    Set.Infinite {m : ℕ | ∀ k ≤ m, (1 + δ m) * μ k < μ (m + 1)} := by
  sorry

/-! ## Dyadic block tail estimates -/

@[blueprint "lem:dyadic-poly"
  (statement := /-- (Polynomial tail estimate.) Let $\eta, \tau \in \mathbb{R}$ with
    $0 \le \eta < \tau$. There exists a constant $C \ge 0$, depending only on $\eta$ and
    $\tau$, with the following property: for any sequences $x, y : \mathbb{N} \to \mathbb{R}$
    such that $x$ is non-decreasing, $y_k \ge 0$ and $y_k \le k^\eta$ for every $k$, and any
    integers $0 \le Q \le R$ with $x_Q \ge e$ and $x_k \ge k^{1+\tau}$ for every
    $k \in [Q, R]$, we have
    \[
      \sum_{k=Q}^R \frac{y_k}{x_k} \le \frac{C}{x_Q^{(\tau-\eta)/(1+\tau)}}.
    \]
  -/)
  (proof := /-- Decompose the index range $[Q, R]$ into dyadic blocks
    $I(j) \coloneq \{k \in [Q, R] : 2^j x_Q \le x_k \le 2^{j+1} x_Q\}$ for $j \ge 0$. By
    monotonicity of $x$ and $x_Q \ge 1$, every $k \in [Q, R]$ lies in some unique $I(j)$
    and we have $\sum_{k=Q}^R y_k/x_k \le \sum_{j \ge 0} (\sum_{k \in I(j)} y_k)/(2^j x_Q)$.
    For $k \in I(j)$, the polynomial bound $x_k \ge k^{1+\tau}$ together with
    $x_k \le 2^{j+1} x_Q$ gives $k \le (2^{j+1} x_Q)^{1/(1+\tau)}$, so
    $|I(j)| \le (2^{j+1} x_Q)^{1/(1+\tau)}$. Combined with $y_k \le k^\eta \le
    (2^{j+1} x_Q)^{\eta/(1+\tau)}$, summing yields $\sum_{k \in I(j)} y_k \le
    (2^{j+1} x_Q)^{(1+\eta)/(1+\tau)}$. Inserting this into the dyadic sum gives
    $\sum_{k=Q}^R y_k/x_k \le \sum_{j \ge 0} (2^{j+1} x_Q)^{(1+\eta)/(1+\tau)}/(2^j x_Q)
    = x_Q^{-(\tau-\eta)/(1+\tau)} \cdot 2^{(1+\eta)/(1+\tau)} \sum_{j \ge 0}
    2^{-j(\tau-\eta)/(1+\tau)}$. The last geometric series converges since
    $\tau > \eta$, and we set $C$ to be the prefactor (which depends only on $\eta$
    and $\tau$). -/)
  (title := /-- Polynomial dyadic tail bound -/)
  (latexEnv := "lemma")]
lemma dyadic_poly (η τ : ℝ) (hη : 0 ≤ η) (hητ : η < τ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x y : ℕ → ℝ) (Q R : ℕ),
        Q ≤ R →
        Real.exp 1 ≤ x Q →
        (∀ k, x k ≤ x (k + 1)) →
        (∀ k, 0 ≤ y k) →
        (∀ k, y k ≤ (k : ℝ) ^ η) →
        (∀ k ∈ Finset.Icc Q R, (k : ℝ) ^ (1 + τ) ≤ x k) →
        (∑ k ∈ Finset.Icc Q R, y k / x k) ≤ C / (x Q) ^ ((τ - η) / (1 + τ)) := by
  sorry

@[blueprint "lem:dyadic-exp"
  (statement := /-- (Exponential tail estimate.) Let $\eta \ge 0$ be a real number. There
    exists a constant $C \ge 0$, depending only on $\eta$, with the following property: for
    any sequences $x, y : \mathbb{N} \to \mathbb{R}$ such that $x$ is non-decreasing,
    $y_k \ge 0$ and $y_k \le k^\eta$ for every $k$, and any integers $0 \le Q \le R$ with
    $x_Q \ge e$ and $x_k \ge e^k$ for every $k \in [Q, R]$, we have
    \[
      \sum_{k=Q}^R \frac{y_k}{x_k} \le C \cdot \frac{(\log x_Q)^{1+\eta}}{x_Q}.
    \]
  -/)
  (proof := /-- Decompose $[Q, R]$ into dyadic blocks
    $I(j) \coloneq \{k \in [Q, R] : 2^j x_Q \le x_k \le 2^{j+1} x_Q\}$ for $j \ge 0$.
    For $k \in I(j)$, the exponential bound $e^k \le x_k \le 2^{j+1} x_Q$ gives
    $k \le \log(2^{j+1} x_Q) = (j+1)\log 2 + \log x_Q$, so $|I(j)| \ll j + \log x_Q$ and
    $y_k \le k^\eta \ll (j + \log x_Q)^\eta$. Summing,
    $\sum_{k \in I(j)} y_k \ll (j + \log x_Q)^{1+\eta}$. Inserting into the dyadic estimate
    gives $\sum_{k=Q}^R y_k/x_k \le \sum_{j \ge 0} (j + \log x_Q)^{1+\eta} / (2^j x_Q)$.
    The standard fact $\sum_{j \ge 0} (j + L)^{1+\eta}/2^j \ll L^{1+\eta}$ for $L \ge 1$
    (proved by splitting the sum at $j = L$ and bounding each part) yields the desired
    bound, with the constant $C$ depending only on $\eta$. -/)
  (title := /-- Exponential dyadic tail bound -/)
  (latexEnv := "lemma")]
lemma dyadic_exp (η : ℝ) (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x y : ℕ → ℝ) (Q R : ℕ),
        Q ≤ R →
        Real.exp 1 ≤ x Q →
        (∀ k, x k ≤ x (k + 1)) →
        (∀ k, 0 ≤ y k) →
        (∀ k, y k ≤ (k : ℝ) ^ η) →
        (∀ k ∈ Finset.Icc Q R, Real.exp k ≤ x k) →
        (∑ k ∈ Finset.Icc Q R, y k / x k) ≤
          C * (Real.log (x Q)) ^ (1 + η) / (x Q) := by
  sorry

/-! ## Local-peak inequality -/

@[blueprint "lem:local-peak"
  (statement := /-- Fix a positive integer $d$ and a tuple of non-negative integers
    $\mathbf{w} = (w_0, \dots, w_{d-1})$ with $w_{d-1} \ge 1$. Set $W \coloneq \max_j w_j$.
    Let $\{a_n\}_{n=0}^\infty$ be a sequence of positive integers, and define
    $\mu_n \coloneq (\log a_n)/c_{\mathbf{w}}^{\,n}$. Suppose $P, Q \in \mathbb{N}$ satisfy
    $Q + 2 \ge P + d$ and $Q \ge 1$, and that
    \[
      \mu_{Q+1} > \Bigl(1 + \tfrac{1}{Q^2}\Bigr) \, \mu_k \quad \text{for every } k \in [P, Q].
    \]
    Then
    \[
      \frac{(a_P a_{P+1} \cdots a_Q)^W}{a_{Q+2-d}^{w_0} a_{Q+3-d}^{w_1} \cdots a_{Q+1}^{w_{d-1}}}
        \le a_{Q+1}^{-1/(Q^2 + 1)}.
    \]
  -/)
  (proof := /-- Set $Q_0 \coloneq Q + 2 - d \ge P$. Using the defining identity
    $W c_{\mathbf{w}}^{d-1} = (c_{\mathbf{w}} - 1) \sum_{j=0}^{d-1} w_j c_{\mathbf{w}}^j$
    from \cref{lem:c-w-spec}, we have
    $W \sum_{k=P}^Q c_{\mathbf{w}}^k \le W c_{\mathbf{w}}^{Q+1}/(c_{\mathbf{w}}-1)
        = c_{\mathbf{w}}^{Q_0} \cdot W c_{\mathbf{w}}^{d-1}/(c_{\mathbf{w}}-1)
        = c_{\mathbf{w}}^{Q_0} \sum_{j=0}^{d-1} w_j c_{\mathbf{w}}^j$.
    Subtracting $c_{\mathbf{w}}^{Q_0} \sum_{j=0}^{d-2} w_j c_{\mathbf{w}}^j$ from both sides
    yields $W \sum_{k=P}^Q c_{\mathbf{w}}^k - c_{\mathbf{w}}^{Q_0} \sum_{j=0}^{d-2} w_j
    c_{\mathbf{w}}^j \le w_{d-1} c_{\mathbf{w}}^{Q+1}$. Now compute, using
    $\delta_Q = 1/Q^2$ and the peak condition together with the rearrangement
    $\delta_Q/(1 + \delta_Q) = 1/(Q^2+1)$,
    \begin{align*}
      \log \frac{(a_P \cdots a_Q)^W}{x_{Q+1}}
      & = W \sum_{k=P}^Q c_{\mathbf{w}}^k \mu_k
          - \sum_{k=Q_0}^{Q+1} w_{k-Q_0} c_{\mathbf{w}}^k \mu_k \\
      & = \sum_{k=P}^{Q_0-1} W c_{\mathbf{w}}^k \mu_k
          + \sum_{k=Q_0}^{Q} (W - w_{k-Q_0}) c_{\mathbf{w}}^k \mu_k
          - w_{d-1} c_{\mathbf{w}}^{Q+1} \mu_{Q+1} \\
      & \le \frac{\mu_{Q+1}}{1+\delta_Q}
          \Bigl(W \sum_{k=P}^Q c_{\mathbf{w}}^k - c_{\mathbf{w}}^{Q_0}
            \sum_{j=0}^{d-2} w_j c_{\mathbf{w}}^j\Bigr)
          - w_{d-1} c_{\mathbf{w}}^{Q+1} \mu_{Q+1} \\
      & \le -\frac{\delta_Q \mu_{Q+1}}{1+\delta_Q} w_{d-1} c_{\mathbf{w}}^{Q+1}
          \le -\frac{c_{\mathbf{w}}^{Q+1} \mu_{Q+1}}{Q^2 + 1}
          = -\frac{\log a_{Q+1}}{Q^2+1}.
    \end{align*}
    Exponentiating gives the asserted inequality. The single use of $w_{d-1} \ge 1$ is in
    the last line, where we drop the factor $w_{d-1}$ from the bound. -/)
  (title := /-- Local-peak inequality -/)
  (latexEnv := "lemma")]
lemma local_peak (d : ℕ) (w : ℕ → ℕ) (hd : 1 ≤ d) (hw : 1 ≤ w (d - 1))
    (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n)
    (P Q : ℕ) (hQ_pos : 1 ≤ Q) (hPQ : P + d ≤ Q + 2)
    (h_peak : ∀ k, P ≤ k → k ≤ Q →
        (1 + 1 / ((Q : ℝ) ^ 2)) * (Real.log (a k) / (c_w d w) ^ k) <
        Real.log (a (Q + 1)) / (c_w d w) ^ (Q + 1)) :
    ((∏ k ∈ Finset.Icc P Q, (a k : ℝ)) ^ ((Finset.range d).sup w)) /
      (∏ j ∈ Finset.range d, (a (Q + 2 + j - d) : ℝ) ^ w j) ≤
        (a (Q + 1) : ℝ) ^ (-(1 / ((Q : ℝ) ^ 2 + 1))) := by
  sorry_using [c_w_spec]

/-! ## Three cases of the limit-vanishing proposition -/

@[blueprint "lem:prop-case-A"
  (statement := /-- (Case (A) of the vanishing-liminf proposition.) Fix a positive integer $d$
    and a tuple $\mathbf{w} = (w_0, \dots, w_{d-1})$ of non-negative integers with
    $w_{d-1} \ge 1$; set $W \coloneq \max_j w_j$. Let $a, b : \mathbb{N} \to \mathbb{N}$
    be sequences of positive integers with $a$ non-decreasing, and let $\eta, \tau$ be reals
    with $0 < \eta < \tau$. Assume $b_n \le n^\eta$ and
    $\prod_{j=0}^{d-1} a_{n+j}^{w_j} \ge n^{1+\tau}$ for every $n \in \mathbb{N}$, and that
    the series $S \coloneq S_{\mathbf{w}}(a, b)$ is summable with sum $S$. Set
    $D_M \coloneq \prod_{k=0}^{M+d-1} a_k^W$ for every $M \ge 0$. If, with
    $\alpha \coloneq (\tau - \eta)/(1+\tau)$ and $K \coloneq \lceil 2/\alpha \rceil$, there
    are infinitely many $M$ such that
    $\prod_{j=0}^{d-1} a_{M+1+j}^{w_j} \ge D_M^{K}$, then for every real $\varepsilon > 0$
    there are infinitely many $M$ with
    $D_M \cdot \bigl(S - \sum_{n=0}^M \tfrac{b_n}{\prod_j a_{n+j}^{w_j}}\bigr) < \varepsilon$. -/)
  (proof := /-- Apply \cref{lem:dyadic-poly} with $x_n = \prod_{j=0}^{d-1} a_{n+j}^{w_j}$ and
    $y_n = b_n$, on the index range $[M+1, R]$, then let $R \to \infty$ to obtain a constant
    $C(\eta, \tau)$ such that $S - \sum_{n=0}^M y_n/x_n \le C / x_{M+1}^{\alpha}$ for all
    sufficiently large $M$ such that $x_{M+1} \ge e$ and the polynomial bound on $x_n$ holds
    for all $n \ge M + 1$ (which is automatic from the hypothesis). For any $M$ in the
    Case (A) hypothesis, $x_{M+1} \ge D_M^K$, so
    $D_M (S - \sum_{n \le M} y_n/x_n) \le C \cdot D_M / x_{M+1}^\alpha
        \le C \cdot x_{M+1}^{1/K - \alpha}$. Since $1/K \le \alpha/2$ by definition of $K$,
    we have $1/K - \alpha \le -\alpha/2 < 0$, and $x_{M+1} \to \infty$ along the
    Case (A) subsequence (since $x_{M+1} \ge D_M^K \ge 1^K = 1$ and $D_M \to \infty$ as
    $M \to \infty$ along this subsequence by integer-positivity arguments — so for any
    $\varepsilon > 0$ we get $D_M (S - \cdot) < \varepsilon$ infinitely often. -/)
  (title := /-- Case (A): tail sum dominates by polynomial bound -/)
  (latexEnv := "lemma")]
lemma prop_case_A (d : ℕ) (w : ℕ → ℕ) (hd : 1 ≤ d) (hw : 1 ≤ w (d - 1))
    (a b : ℕ → ℕ) (η τ : ℝ) (hη : 0 < η) (hητ : η < τ)
    (ha_mono : ∀ n, a n ≤ a (n + 1)) (ha_pos : ∀ n, 0 < a n)
    (hb_pos : ∀ n, 0 < b n)
    (hb_bd : ∀ n : ℕ, (b n : ℝ) ≤ (n : ℝ) ^ η)
    (ha_bd : ∀ n : ℕ, ((n : ℝ) ^ (1 + τ)) ≤
        ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)
    (S : ℝ)
    (hS_sum : HasSum (fun n => (b n : ℝ) /
        (∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)) S)
    (hcase_A : ∃ᶠ M in Filter.atTop,
        (∏ k ∈ Finset.range (M + d), (a k : ℝ) ^ ((Finset.range d).sup w)) ^
          (⌈(2 : ℝ) / ((τ - η) / (1 + τ))⌉₊ : ℕ) ≤
        ∏ j ∈ Finset.range d, (a (M + 1 + j) : ℝ) ^ w j) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ M in Filter.atTop,
      (∏ k ∈ Finset.range (M + d), (a k : ℝ) ^ ((Finset.range d).sup w)) *
        (S - ∑ n ∈ Finset.range (M + 1),
          (b n : ℝ) / (∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)) < ε := by
  sorry_using [dyadic_poly]

@[blueprint "lem:prop-case-B"
  (statement := /-- (Case (B) of the vanishing-liminf proposition.) Same setting and notation
    as in \cref{lem:prop-case-A}. Assume in addition that $a_n \ge e^n$ for every $n$, and
    that $\limsup_{n \to \infty} a_n^{1/c_{\mathbf{w}}^{\,n}} = \infty$. Then for every real
    $\varepsilon > 0$ there are infinitely many $M$ with $D_M \cdot (S - \text{partial sum}) <
    \varepsilon$. -/)
  (proof := /-- Set $\mu_n \coloneq (\log a_n)/c_{\mathbf{w}}^n$ and $\delta_n = 1/n^2$.
    Apply \cref{lem:borel-peak} with these $\mu, \delta$: the assumption $a_n \ge e^n$ gives
    $\mu_n \ge n/c^n > 0$, summability of $\delta_n = 1/n^2$ is classical, and
    $\limsup \mu_n = \infty$ comes from the hypothesis $\limsup a_n^{1/c^n} = \infty$. The
    lemma yields infinitely many peak indices $M \in \mathcal{P}$. Take such $M$ large.
    Apply \cref{lem:dyadic-exp} with $x_n = \prod_j a_{n+j}^{w_j}$ and $y_n = b_n$ on
    $[M+1, R]$, $R \to \infty$, and use $x_n \ge a_n \ge e^n$ (since $w_{d-1} \ge 1$ gives
    $x_n \ge a_n$ as $a_n \ge 1$); this gives a constant $C$ with
    $S - \sum_{n \le M} y_n/x_n \ll (\log x_{M+1})^{1+\eta}/x_{M+1}$. Apply
    \cref{lem:local-peak} with $P = 0$, $Q = M$ to bound $D_M / x_{M+1} \le
    a_{M+1}^{-1/(M^2+1)}$. Combining yields $\log(D_M (S - \sum_{n \le M})) \le -\log
    a_{M+1}/(M^2+1) + (1+\eta) \log\log x_{M+1} + O(1)$. Since
    $\log a_{M+1} = c^{M+1} \mu_{M+1} \to \infty$ along $\mathcal{P}$ much faster than
    $M^2 \cdot \log\log x_{M+1}$, the right-hand side tends to $-\infty$, so
    $D_M (S - \cdot) \to 0$ along $\mathcal{P}$. -/)
  (title := /-- Case (B): super-exponential growth of all $a_n$ -/)
  (latexEnv := "lemma")]
lemma prop_case_B (d : ℕ) (w : ℕ → ℕ) (hd : 1 ≤ d) (hw : 1 ≤ w (d - 1))
    (a b : ℕ → ℕ) (η τ : ℝ) (hη : 0 < η) (hητ : η < τ)
    (ha_mono : ∀ n, a n ≤ a (n + 1)) (ha_pos : ∀ n, 0 < a n)
    (hb_pos : ∀ n, 0 < b n)
    (hb_bd : ∀ n : ℕ, (b n : ℝ) ≤ (n : ℝ) ^ η)
    (ha_bd : ∀ n : ℕ, ((n : ℝ) ^ (1 + τ)) ≤
        ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)
    (S : ℝ)
    (hS_sum : HasSum (fun n => (b n : ℝ) /
        (∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)) S)
    (ha_exp : ∀ n : ℕ, Real.exp n ≤ (a n : ℝ))
    (ha_limsup : ∀ K : ℝ, ∃ᶠ n in Filter.atTop,
        K < (a n : ℝ) ^ (1 / (c_w d w) ^ n)) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ M in Filter.atTop,
      (∏ k ∈ Finset.range (M + d), (a k : ℝ) ^ ((Finset.range d).sup w)) *
        (S - ∑ n ∈ Finset.range (M + 1),
          (b n : ℝ) / (∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)) < ε := by
  sorry_using [borel_peak, dyadic_exp, local_peak]

@[blueprint "lem:prop-case-C"
  (statement := /-- (Case (C) of the vanishing-liminf proposition.) Same setting and notation
    as in \cref{lem:prop-case-A}. Assume that with $K \coloneq \lceil 2/\alpha \rceil$ where
    $\alpha = (\tau - \eta)/(1+\tau)$, the inequality
    $\prod_{j=0}^{d-1} a_{n+1+j}^{w_j} < D_n^K$ holds for all sufficiently large $n$ (i.e., the
    Case (A) hypothesis fails), and that $a_n < e^n$ for infinitely many $n$ (i.e., the
    Case (B) hypothesis fails); also assume $\limsup_{n \to \infty} a_n^{1/c_{\mathbf{w}}^n}
    = \infty$. Then for every real $\varepsilon > 0$ there are infinitely many $M$ with
    $D_M \cdot (S - \text{partial sum}) < \varepsilon$. -/)
  (proof := /-- Set $\mu_n = (\log a_n)/c_{\mathbf{w}}^n$ and $\delta_n = 1/n^2$. By
    \cref{lem:borel-peak} the peak set $\mathcal{P}$ is infinite. Take a large $R \in
    \mathcal{P}$ with $\mu_{R+1} > 1$ and $c_{\mathbf{w}}^{R+1} > R+1$; this implies
    $a_{R+1} > e^{R+1}$. Let $P = P(R) < R$ be the largest index with $a_P < e^P$ (which
    exists by the second hypothesis for $R$ large enough). Bound $D_P \le a_P^{P W} \le
    e^{P^2 W}$. Using the failure of Case (A), iterate the bound $a_{n+1} \le x_{n+1}
    \le D_n^K$ to derive $D_{P + k} \le D_P^{A^k}$ for an absolute constant $A$ and
    $k \ge 1$, so $\mu_{P+k} \le A^{k+1}$ for $k \ge 1$. From $\mu_{R+1} \to \infty$ along
    $\mathcal P$ and $\mu_{R+1} \le A^{R-P+2}$, deduce $R - P(R) \to \infty$. Define
    $\mathcal P^* \coloneq \{m \in [P+d, R] : \mu_{m+1} > 1, \mu_{m+1} > (1+\delta_m)
    \max_{P \le k \le m} \mu_k\}$. Since $R \in \mathcal P^*$, $\mathcal P^* \neq \emptyset$;
    let $Q = Q(R)$ be its smallest element. By \cref{lem:borel-peak} arguments and the
    minimality of $Q$, $\max_{P \le k \le Q} \mu_k \le A^{d+2}$, so $\mu_{Q+1} >
    (1+\delta_Q) A^{d+2}$. Split $D_Q r_Q = \Sigma_1(R) + \Sigma_2(R)$ with
    $\Sigma_1 = D_Q \sum_{n=Q+1}^R y_n/x_n$ and $\Sigma_2 = D_Q \sum_{n>R} y_n/x_n$.
    Estimate $\Sigma_1$ using \cref{lem:dyadic-exp} (with $x_n \ge a_n \ge e^n$ for
    $n \in [P+1, R+1]$) and \cref{lem:local-peak} (applied at $P, Q$); the dominant term
    is $-c^{Q+1}/(Q^2+1)$ which goes to $-\infty$ as $Q \to \infty$, so $\Sigma_1 \to 0$.
    Estimate $\Sigma_2$ using \cref{lem:dyadic-poly} with $x_{R+1} \ge n^{1+\tau}$ and the
    bound $\log D_Q \ll c^R$ (also derived from the $\mu$-bounds via geometric summation
    on the powers of $c_{\mathbf{w}}$); the dominant term is $-\alpha c^{R+1} \mu_{R+1}$ which goes to
    $-\infty$ along $\mathcal P$ since $\mu_{R+1} \to \infty$. Combining, $D_Q r_Q \to 0$
    along the chosen subsequence. -/)
  (title := /-- Case (C): neither (A) nor (B) holds -/)
  (latexEnv := "lemma")]
lemma prop_case_C (d : ℕ) (w : ℕ → ℕ) (hd : 1 ≤ d) (hw : 1 ≤ w (d - 1))
    (a b : ℕ → ℕ) (η τ : ℝ) (hη : 0 < η) (hητ : η < τ)
    (ha_mono : ∀ n, a n ≤ a (n + 1)) (ha_pos : ∀ n, 0 < a n)
    (hb_pos : ∀ n, 0 < b n)
    (hb_bd : ∀ n : ℕ, (b n : ℝ) ≤ (n : ℝ) ^ η)
    (ha_bd : ∀ n : ℕ, ((n : ℝ) ^ (1 + τ)) ≤
        ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)
    (S : ℝ)
    (hS_sum : HasSum (fun n => (b n : ℝ) /
        (∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)) S)
    (hnotA : ∀ᶠ n in Filter.atTop,
        (∏ j ∈ Finset.range d, (a (n + 1 + j) : ℝ) ^ w j) <
        (∏ k ∈ Finset.range (n + d), (a k : ℝ) ^ ((Finset.range d).sup w)) ^
          (⌈(2 : ℝ) / ((τ - η) / (1 + τ))⌉₊ : ℕ))
    (hnotB : ∃ᶠ n in Filter.atTop, (a n : ℝ) < Real.exp n)
    (ha_limsup : ∀ K : ℝ, ∃ᶠ n in Filter.atTop,
        K < (a n : ℝ) ^ (1 / (c_w d w) ^ n)) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ M in Filter.atTop,
      (∏ k ∈ Finset.range (M + d), (a k : ℝ) ^ ((Finset.range d).sup w)) *
        (S - ∑ n ∈ Finset.range (M + 1),
          (b n : ℝ) / (∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)) < ε := by
  sorry_using [borel_peak, dyadic_poly, dyadic_exp, local_peak]

/-! ## The vanishing-liminf proposition -/

@[blueprint "lem:liminf-zero"
  (statement := /-- (Vanishing-liminf proposition.) Fix a positive integer $d$ and a tuple
    $\mathbf{w} = (w_0, \dots, w_{d-1})$ of non-negative integers with $w_{d-1} \ge 1$; set
    $W = \max_j w_j$. Let $a, b : \mathbb{N} \to \mathbb{N}$ be sequences of positive integers
    with $a$ non-decreasing, and let $\eta, \tau$ be reals with $0 < \eta < \tau$. Assume
    $b_n \le n^\eta$ and $\prod_{j=0}^{d-1} a_{n+j}^{w_j} \ge n^{1+\tau}$ for every
    $n \in \mathbb{N}$, and $\limsup_{n \to \infty} a_n^{1/c_{\mathbf{w}}^n} = \infty$.
    Assume the series $S \coloneq S_{\mathbf{w}}(a, b)$ is summable with sum $S$. Then,
    setting $D_M \coloneq \prod_{k=0}^{M+d-1} a_k^W$, we have for every real $\varepsilon > 0$
    infinitely many $M$ with $D_M \cdot (S - \text{partial sum to }M) < \varepsilon$. -/)
  (proof := /-- Set $\alpha = (\tau - \eta)/(1+\tau) > 0$ and $K = \lceil 2/\alpha \rceil$.
    Consider three exhaustive cases:
    \begin{itemize}
    \item If there are infinitely many $M$ with $\prod_{j} a_{M+1+j}^{w_j} \ge D_M^K$
      (Case (A)), the conclusion follows from \cref{lem:prop-case-A}.
    \item Otherwise, $\prod_j a_{n+1+j}^{w_j} < D_n^K$ for all sufficiently large $n$. If
      moreover $a_n \ge e^n$ for all $n$ (Case (B)), \cref{lem:prop-case-B} closes the
      proof. (Exception: the Case (B) hypothesis as stated requires $a_n \ge e^n$ for every
      $n$; the implication ``Case (B)'' from non-Case (A) plus exponential growth still
      works because Case (B) only uses the exponential lower bound, not non-Case (A).)
    \item Otherwise, $a_n < e^n$ for infinitely many $n$, and \cref{lem:prop-case-C} closes
      the proof.
    \end{itemize}
    In every case the conclusion holds, completing the proof. -/)
  (title := /-- Vanishing-liminf proposition -/)
  (latexEnv := "lemma")]
lemma liminf_zero (d : ℕ) (w : ℕ → ℕ) (hd : 1 ≤ d) (hw : 1 ≤ w (d - 1))
    (a b : ℕ → ℕ) (η τ : ℝ) (hη : 0 < η) (hητ : η < τ)
    (ha_mono : ∀ n, a n ≤ a (n + 1)) (ha_pos : ∀ n, 0 < a n)
    (hb_pos : ∀ n, 0 < b n)
    (hb_bd : ∀ n : ℕ, (b n : ℝ) ≤ (n : ℝ) ^ η)
    (ha_bd : ∀ n : ℕ, ((n : ℝ) ^ (1 + τ)) ≤
        ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)
    (ha_limsup : ∀ K : ℝ, ∃ᶠ n in Filter.atTop,
        K < (a n : ℝ) ^ (1 / (c_w d w) ^ n))
    (S : ℝ)
    (hS_sum : HasSum (fun n => (b n : ℝ) /
        (∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)) S) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ M in Filter.atTop,
      (∏ k ∈ Finset.range (M + d), (a k : ℝ) ^ ((Finset.range d).sup w)) *
        (S - ∑ n ∈ Finset.range (M + 1),
          (b n : ℝ) / (∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)) < ε := by
  sorry_using [prop_case_A, prop_case_B, prop_case_C]

/-! ## Negative construction: interval-of-sums covering -/

@[blueprint "lem:negative-construction"
  (statement := /-- Fix a positive integer $d$ and a tuple of non-negative integers
    $\mathbf{w} = (w_0, \dots, w_{d-1})$ with $w_{d-1} \ge 1$. Let $\{\beta_n\}_{n=0}^\infty$
    and $\{\gamma_n\}_{n=0}^\infty$ be strictly increasing sequences of positive integers with
    $\beta_n \le \gamma_n$ for every $n$, such that
    \[
      \sum_{n=0}^\infty \frac{1}{\beta_n^{w_0} \beta_{n+1}^{w_1} \cdots \beta_{n+d-1}^{w_{d-1}}}
        < \infty, \qquad \lim_{n \to \infty} \frac{\beta_n}{\gamma_n} = 0,
    \]
    and
    \[
      \lim_{n \to \infty} \Bigl(\frac{\beta_n}{\gamma_{n+1}}\Bigr)^{w_0} \cdots
        \Bigl(\frac{\beta_{n+d-2}}{\gamma_{n+d-1}}\Bigr)^{w_{d-2}}
        \Bigl(\frac{\beta_{n+d-1}}{\beta_{n+d}}\Bigr)^{w_{d-1}} \beta_{n+d-1} = \infty.
    \]
    Then there exists a sequence $a : \mathbb{N} \to \mathbb{N}$ with $\beta_n \le a_n
    \le \gamma_n$ for every $n$ such that
    $S_{\mathbf{w}}(\{a_n\}_{n=0}^\infty, \{1\}_{n=0}^\infty) \in \mathbb{Q}$. -/)
  (proof := /-- Define $J_n \coloneq [\beta_n, \gamma_n] \cap \mathbb{N}$ for every $n$.
    The strategy is to show that the set
    $\{S(\{a_n\}) : \forall n,\ a_n \in J_n\}$ is a finite union of non-degenerate compact
    intervals, hence contains a rational number. The key step is: for all sufficiently large
    $N$ and all choices of $a_0, \dots, a_N \in \prod_{n \le N} J_n$, the closed interval
    $[S(a_0, \dots, a_N, \gamma_{N+1}, \gamma_{N+2}, \dots),\,
      S(a_0, \dots, a_N, \beta_{N+1}, \beta_{N+2}, \dots)]$
    is covered by the union over $a_{N+1} \in J_{N+1}$ of the intervals
    $[S(a_0, \dots, a_{N+1}, \gamma_{N+2}, \dots),\,
      S(a_0, \dots, a_{N+1}, \beta_{N+2}, \dots)]$.
    This covering reduces by a comparison of the two contributing terms (those at indices
    $n = N - d + 2$ and $n = N - d + 3$) and an algebraic rearrangement, using
    $\lim_x x(1 - (x/(x+1))^{w_{d-1}}) = w_{d-1}$ and the second limit hypothesis to deduce
    the relevant inequality. Iterating from a base $M$ where the covering starts to hold,
    every value in the master interval is attained as $S(\{a_n\})$ for a suitable choice;
    in particular, since the master interval has positive length (by summability and the
    strict monotonicity), it must contain a rational number $q$, and we obtain the desired
    sequence. -/)
  (title := /-- Interval-of-sums covering lemma -/)
  (latexEnv := "lemma")]
lemma negative_construction (d : ℕ) (w : ℕ → ℕ) (hd : 1 ≤ d) (hw : 1 ≤ w (d - 1))
    (β γ : ℕ → ℕ)
    (hβ_pos : ∀ n, 0 < β n) (hγ_pos : ∀ n, 0 < γ n)
    (hβ_mono : StrictMono β) (hγ_mono : StrictMono γ)
    (hβγ : ∀ n, β n ≤ γ n)
    (hβ_summable : Summable (fun n : ℕ => (1 : ℝ) /
        (∏ j ∈ Finset.range d, (β (n + j) : ℝ) ^ w j)))
    (hβγ_lim : Filter.Tendsto (fun n : ℕ => (β n : ℝ) / γ n) Filter.atTop (nhds 0))
    (hcond : Filter.Tendsto
        (fun n : ℕ => (β (n + d - 1) : ℝ) *
            (∏ j ∈ Finset.range (d - 1),
                ((β (n + j) : ℝ) / (γ (n + 1 + j) : ℝ)) ^ w j) *
            (((β (n + d - 1) : ℝ) / (β (n + d) : ℝ)) ^ w (d - 1)))
        Filter.atTop Filter.atTop) :
    ∃ a : ℕ → ℕ, (∀ n, β n ≤ a n ∧ a n ≤ γ n) ∧
        ∃ q : ℚ, S_w_seq d w a (fun _ => 1) = (q : ℝ) := by
  sorry

/-! ## Target theorems -/

@[blueprint "thm:gen"
  (statement := /-- (Theorem~\ref{thm:erdos1051-gen} of the paper.) Fix a positive integer
    $d$ and a tuple of non-negative integers $\mathbf{w} = (w_0, \dots, w_{d-1})$ with
    $w_{d-1} \ge 1$. Let $\{a_n\}_{n=0}^\infty$ and $\{b_n\}_{n=0}^\infty$ be sequences of
    positive integers, with $\{a_n\}$ non-decreasing, and assume there exist real numbers
    $0 < \eta < \tau$ such that
    \[
      b_n \le n^\eta, \qquad
      a_n^{w_0} a_{n+1}^{w_1} \cdots a_{n+d-1}^{w_{d-1}} \ge n^{1+\tau}
    \]
    for every $n \in \mathbb{N}$. Assume further that
    $\limsup_{n \to \infty} a_n^{1/c_{\mathbf{w}}^{\,n}} = \infty$. Then the infinite sum
    $S_{\mathbf{w}}(\{a_n\}, \{b_n\})$ from \cref{def:S-w-seq} is irrational. -/)
  (proof := /-- The series $S \coloneq S_{\mathbf{w}}(\{a_n\}, \{b_n\}) = \sum_{n=0}^\infty
    b_n / \prod_{j=0}^{d-1} a_{n+j}^{w_j}$ is summable: each term is bounded above by
    $n^\eta / n^{1+\tau} = n^{-(1 + \tau - \eta)}$ for large $n$, and $\tau > \eta$ ensures
    $1 + \tau - \eta > 1$, giving convergence. Set
    $D_M \coloneq \prod_{k=0}^{M+d-1} a_k^W$ where $W = \max_j w_j$. For every $M \ge 0$
    and every $n \le M$, the denominator $\prod_{j=0}^{d-1} a_{n+j}^{w_j}$ divides $D_M$,
    so $D_M \cdot \sum_{n=0}^M b_n/\prod_j a_{n+j}^{w_j}$ is a positive integer. Apply
    \cref{lem:liminf-zero} to obtain that, for every $\varepsilon > 0$, there exist
    infinitely many $M$ with $D_M(S - \text{partial sum to }M) < \varepsilon$. The hypothesis
    $b_n > 0$ ensures the truncated sums are strictly less than $S$ for every $M$. By
    \cref{lem:mahler-criterion} (applied to $z_n = b_n / \prod_j a_{n+j}^{w_j}$ — which is a
    positive rational since $a_n, b_n \in \mathbb{N}$ — together with the divisibility and
    summability and infinitude-of-positive-terms verified above), we conclude that $S$ is
    irrational. -/)
  (title := /-- Theorem~\ref{thm:erdos1051-gen}: irrationality of $S_{\mathbf{w}}$ -/)
  (latexEnv := "theorem")]
theorem gen (d : ℕ) (w : ℕ → ℕ) (hd : 1 ≤ d) (hw : 1 ≤ w (d - 1))
    (a b : ℕ → ℕ) (η τ : ℝ) (hη : 0 < η) (hητ : η < τ)
    (ha_mono : ∀ n, a n ≤ a (n + 1)) (ha_pos : ∀ n, 0 < a n)
    (hb_pos : ∀ n, 0 < b n)
    (hb_bd : ∀ n : ℕ, (b n : ℝ) ≤ (n : ℝ) ^ η)
    (ha_bd : ∀ n : ℕ, ((n : ℝ) ^ (1 + τ)) ≤
        ∏ j ∈ Finset.range d, (a (n + j) : ℝ) ^ w j)
    (ha_limsup : ∀ K : ℝ, ∃ᶠ n in Filter.atTop,
        K < (a n : ℝ) ^ (1 / (c_w d w) ^ n)) :
    Irrational (S_w_seq d w a b) := by
  sorry_using [mahler_criterion, liminf_zero]

@[blueprint "thm:sharp-T1"
  (statement := /-- (Part (\ref{it:T1}) of Theorem~\ref{thm:erdos1051-sharp}.) Fix a positive
    integer $d$ and let $\psi_d$ be the constant from \cref{def:psi-d}. If a non-decreasing
    sequence of positive integers $\{a_n\}_{n=0}^\infty$ satisfies
    $\lim_{n \to \infty} a_n^{1/\psi_d^{\,n}} = \infty$, then the infinite sum
    \[
      \sum_{n=0}^\infty \frac{1}{a_n a_{n+1} \cdots a_{n+d-1}}
    \]
    is irrational. -/)
  (proof := /-- We invoke \cref{thm:gen} with the constant weight tuple
    $\mathbf{w}_0 \coloneq (1, 1, \dots, 1)$ of length $d$, so $W = 1$ and
    $S_{\mathbf{w}_0}(\{a_n\}, \{1\}_{n=0}^\infty) = \sum_n 1/(a_n \cdots a_{n+d-1})$. By
    \cref{lem:psi-eq-c-w-and-c-tilde-w-of-ones}, $c_{\mathbf{w}_0} = \psi_d$, so the
    hypothesis $\lim a_n^{1/\psi_d^n} = \infty$ becomes $\lim a_n^{1/c_{\mathbf{w}_0}^n}
    = \infty$, hence in particular the corresponding $\limsup$ is infinite, giving the
    last hypothesis of \cref{thm:gen}. By \cref{lem:lim-rapid-implies-poly-bound} applied to
    $a$ at base $\psi_d$ (which is $> 1$ for $d \ge 1$ by \cref{lem:psi-spec}), for
    every $\tau > 0$ we have $a_n \ge n^{1+\tau}$ for sufficiently large $n$, and in
    particular $\prod_{j=0}^{d-1} a_{n+j} \ge a_{n+d-1} \ge n^{1+\tau}$ for sufficiently
    large $n$. After absorbing the finitely many small indices into a sequence redefinition
    that does not affect rationality, this gives the polynomial-growth hypothesis with
    $\eta = 1/2$ (taking $b_n = 1 \le n^{1/2}$) and $\tau$ chosen $> 1/2$ from the previous
    step. The remaining hypotheses ($a$ non-decreasing positive, $b_n = 1$ positive) are
    immediate. \cref{thm:gen} applied with these data yields the irrationality of the
    sum. -/)
  (title := /-- Theorem~\ref{thm:erdos1051-sharp}, Part (\ref{it:T1}): irrationality with $\psi$-growth -/)
  (latexEnv := "theorem")]
theorem sharp_T1 (d : ℕ) (hd : 1 ≤ d) (a : ℕ → ℕ)
    (ha_mono : ∀ n, a n ≤ a (n + 1)) (ha_pos : ∀ n, 0 < a n)
    (ha_lim : Filter.Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (psi_d d) ^ n))
        Filter.atTop Filter.atTop) :
    Irrational (S_w_seq d (fun _ => 1) a (fun _ => 1)) := by
  sorry_using [gen, psi_eq_c_w_and_c_tilde_w_of_ones, lim_rapid_implies_poly_bound, psi_spec]

@[blueprint "thm:sharp-T2"
  (statement := /-- (Part (\ref{it:T2}) of Theorem~\ref{thm:erdos1051-sharp}.) Fix a positive
    integer $d$ and let $\psi_d$ be the constant from \cref{def:psi-d}. For every real
    $C \in (1, \infty)$ there exists a strictly increasing sequence $\{a_n\}_{n=0}^\infty$
    of positive integers with $\lim_{n \to \infty} a_n^{1/\psi_d^{\,n}} = C$ such that the
    infinite sum $\sum_{n=0}^\infty 1/(a_n a_{n+1} \cdots a_{n+d-1})$ is a rational
    number. -/)
  (proof := /-- We construct $\beta_n \coloneq \lfloor C^{c^n + n^2 + 1} \rfloor$ and
    $\gamma_n \coloneq \lfloor C^{c^n + n^2 + n} \rfloor$, where
    $c \coloneq \tilde{c}_{\mathbf{w}_0} = \psi_d$ by \cref{lem:psi-eq-c-w-and-c-tilde-w-of-ones}
    (with $\mathbf{w}_0 = (1, \dots, 1)$). The defining identity
    $\widetilde{P}_{\mathbf{w}_0}(\psi_d) = 0$ from \cref{lem:c-tilde-w-spec} together with
    $\mathbf{w}_0 = (1, \dots, 1)$ gives $(c-1)\sum_{j=0}^{d-1} c^j - c^{d-1} = 0$, which we
    use to verify the divergence-to-infinity hypothesis of \cref{lem:negative-construction};
    explicitly, the limit reduces algebraically to
    $\lim_n C^{n^2 + O(n)} = \infty$. The summability of $\sum_n 1/(\beta_n \cdots
    \beta_{n+d-1})$ and $\lim_n \beta_n/\gamma_n = 0$ are also straightforward.
    \cref{lem:negative-construction} produces a sequence $a$ with $\beta_n \le a_n \le
    \gamma_n$ such that the sum is rational. The growth $a_n^{1/\psi_d^n}$ is sandwiched
    between $\beta_n^{1/\psi_d^n} \to C$ and $\gamma_n^{1/\psi_d^n} \to C$, so converges to
    $C$. The sequence $a$ is monotone increasing eventually (since $\gamma_n < \beta_{n+1}$
    for large $n$ by the rapid growth); after redefining a finite initial segment to make
    it strictly increasing throughout (which preserves rationality of the sum), we obtain
    the asserted strictly increasing sequence. -/)
  (title := /-- Theorem~\ref{thm:erdos1051-sharp}, Part (\ref{it:T2}): rational sum at $\psi$-growth -/)
  (latexEnv := "theorem")]
theorem sharp_T2 (d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 1 < C) :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (psi_d d) ^ n)) Filter.atTop (nhds C) ∧
      ∃ q : ℚ, S_w_seq d (fun _ => 1) a (fun _ => 1) = (q : ℝ) := by
  sorry_using [negative_construction, psi_eq_c_w_and_c_tilde_w_of_ones, c_tilde_w_spec]

@[blueprint "thm:que"
  (statement := /-- (Question~\ref{que:erdos1051} of Erd\H{o}s and Graham, answered
    affirmatively.) Let $\{a_n\}_{n=0}^\infty$ be a strictly increasing sequence of positive
    integers with $\liminf_{n \to \infty} a_n^{1/2^n} > 1$. Then the infinite sum
    \[
      \sum_{n=0}^\infty \frac{1}{a_n a_{n+1}}
    \]
    is irrational. -/)
  (proof := /-- Specialise \cref{thm:sharp-T1} to $d = 2$, in which case $\psi_2$ is the
    golden ratio $(1 + \sqrt{5})/2 \approx 1.618 < 2$, the unique solution greater than $1$
    of $\psi^2 = \psi + 1$ (this characterisation comes from \cref{lem:psi-spec} for $d = 2$).
    By \cref{lem:liminf-rapid-implies-lim-rapid} with $b = 2$ and $\theta = \psi_2$ (using
    $\psi_2 < 2$, again from \cref{lem:psi-spec}), the hypothesis
    $\liminf a_n^{1/2^n} > 1$ implies $\lim a_n^{1/\psi_2^n} = \infty$. Strict monotonicity
    of $a$ implies in particular that $a$ is non-decreasing, and the sequence is positive
    by hypothesis. Applying \cref{thm:sharp-T1} with $d = 2$ to $a$ now yields the
    irrationality of $\sum_{n=0}^\infty 1/(a_n a_{n+1})$. -/)
  (title := /-- Erd\H{o}s--Graham question 1051 in the affirmative -/)
  (latexEnv := "theorem")]
theorem que (a : ℕ → ℕ)
    (ha_mono : StrictMono a) (ha_pos : ∀ n, 0 < a n)
    (ha_liminf : 1 < Filter.liminf (fun n : ℕ => (a n : ℝ) ^ (1 / (2 : ℝ) ^ n))
        Filter.atTop) :
    Irrational (S_w_seq 2 (fun _ => 1) a (fun _ => 1)) := by
  sorry_using [sharp_T1, liminf_rapid_implies_lim_rapid, psi_spec]
