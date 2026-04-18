import Mathlib
import Architect

set_option linter.all false
set_option maxHeartbeats 0

open Classical

/-!
# Erdős–Graham Problem 1051: Irrationality of rapidly converging series

This blueprint formalizes the main results of

> K. Barreto, J. Kang, S. Kim, V. Kovač, S. Zhang.
> *Irrationality of rapidly converging series: A problem of Erdős and Graham.*

which resolves Question 1051 of Erdős–Graham (1980) and establishes a sharp
threshold for the irrationality of weighted Ahmes-type series.

The targets are:

* `thm:erdos1051-gen` — a general irrationality theorem for weighted series
  `∑ b_n / (a_n^{w_0} ⋯ a_{n+d-1}^{w_{d-1}})`.
* `thm:erdos1051-sharp-t1` — its specialization to equal weights, giving
  the ψ-threshold (where `ψ^d = ψ^{d-1} + 1`).
* `thm:erdos1051-sharp-t2` — sharpness: the threshold is reached by an
  explicit rational series.
* `thm:erdos1051-que` — the original Erdős–Graham Question 1051, answered
  in the positive.
-/

/-!
## §1. The defining polynomial and its positive root
-/

@[blueprint "def:p-w"
  (statement := /-- Fix an integer $d\ge 1$ and a tuple $\mathbf{w}=(w_0,\dots,w_{d-1})\in\mathbb{N}^d$, and set $W\coloneqq\max\{w_0,\dots,w_{d-1}\}$. The polynomial $P_{\mathbf{w}}\in\mathbb{R}[X]$ is defined by
\[
P_{\mathbf{w}}(X)\coloneq (X-1)\sum_{j=0}^{d-1} w_j X^{\,j}\;-\;W\,X^{d-1}.
\] -/)
  (title := /-- The polynomial $P_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def p_w (d : ℕ) (w : Fin d → ℕ) : Polynomial ℝ :=
  let W : ℕ := (Finset.univ : Finset (Fin d)).sup w
  (Polynomial.X - Polynomial.C 1) *
      (∑ j : Fin d, (Polynomial.C (w j : ℝ)) * Polynomial.X ^ (j : ℕ))
    - Polynomial.C (W : ℝ) * Polynomial.X ^ (d - 1)

@[blueprint "lem:p-w-unique-positive-root"
  (statement := /-- Fix an integer $d\ge 1$ and $\mathbf{w}=(w_0,\dots,w_{d-1})\in\mathbb{N}^d$ with $w_{d-1}\ge 1$. Then the polynomial $P_{\mathbf{w}}$ defined in \cref{def:p-w} has a unique positive real root, which moreover lies in the open interval $(1,\infty)$. -/)
  (proof := /-- It is immediate that $P_{\mathbf{w}}$ is negative on $(0,1]$, because the first summand $(X-1)\sum_{j} w_j X^{\,j}$ is non-positive there and $-W X^{d-1}\le -W<0$ by the hypothesis $w_{d-1}\ge 1\Rightarrow W\ge 1$. On the other hand, writing
\[
P_{\mathbf{w}}(X) = (X-1)Q(X) - W,\qquad Q(X)\coloneq w_{d-1}X^{d-1} - \sum_{j=0}^{d-2}(W-w_j)X^{\,j},
\]
Descartes' rule of signs applied to $Q$ shows $Q$ has at most one positive root, and hence on $(1,\infty)$ the function $X\mapsto (X-1)Q(X)$ is strictly increasing from $0$ to $+\infty$ once $Q>0$. Consequently $P_{\mathbf{w}}$ has exactly one positive root, and that root exceeds $1$. -/)
  (title := /-- Unique positive root of $P_{\mathbf{w}}$ -/)
  (latexEnv := "lemma")]
lemma p_w_unique_positive_root (d : ℕ) (hd : 0 < d) (w : Fin d → ℕ)
    (hw : 1 ≤ w ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩) :
    ∃! x : ℝ, 1 < x ∧ Polynomial.eval x (p_w d w) = 0 := by
  sorry

@[blueprint "def:c-w"
  (statement := /-- Fix an integer $d\ge 1$ and $\mathbf{w}=(w_0,\dots,w_{d-1})\in\mathbb{N}^d$ with $w_{d-1}\ge 1$. The quantity $c_{\mathbf{w}}\in(1,\infty)$ is defined as the unique positive real root of $P_{\mathbf{w}}$ (\cref{def:p-w}); its existence and uniqueness are \cref{lem:p-w-unique-positive-root}. For input data that violates the hypothesis we set $c_{\mathbf{w}}\coloneq 2$ as a harmless default. -/)
  (title := /-- The exponent $c_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def c_w (d : ℕ) (w : Fin d → ℕ) : ℝ :=
  if h : ∃ x : ℝ, 1 < x ∧ Polynomial.eval x (p_w d w) = 0 then
    Classical.choose h
  else
    2

@[blueprint "lem:c-w-spec"
  (statement := /-- Fix an integer $d\ge 1$ and $\mathbf{w}=(w_0,\dots,w_{d-1})\in\mathbb{N}^d$ with $w_{d-1}\ge 1$. The number $c_{\mathbf{w}}$ (\cref{def:c-w}) satisfies $c_{\mathbf{w}}>1$ and is a root of $P_{\mathbf{w}}$, i.e.\ $P_{\mathbf{w}}(c_{\mathbf{w}})=0$. -/)
  (proof := /-- By \cref{lem:p-w-unique-positive-root} there is a (unique) $x_0\in(1,\infty)$ with $P_{\mathbf{w}}(x_0)=0$, and in particular the existential in \cref{def:c-w} is satisfied. By the defining Classical choice of \cref{def:c-w}, $c_{\mathbf{w}}=\operatorname{Classical.choose}(\cdot)$ is then equal to the unique witness $x_0$, hence $c_{\mathbf{w}}>1$ and $P_{\mathbf{w}}(c_{\mathbf{w}})=0$. -/)
  (title := /-- $c_{\mathbf{w}}$ is a root of $P_{\mathbf{w}}$ in $(1,\infty)$ -/)
  (latexEnv := "lemma")]
lemma c_w_spec (d : ℕ) (hd : 0 < d) (w : Fin d → ℕ)
    (hw : 1 ≤ w ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩) :
    1 < c_w d w ∧ Polynomial.eval (c_w d w) (p_w d w) = 0 := by
  sorry_using [p_w_unique_positive_root]

/-!
## §2. The auxiliary polynomial $\widetilde{P}_{\mathbf{w}}$ and its root
-/

@[blueprint "def:p-w-tilde"
  (statement := /-- Fix an integer $d\ge 1$ and $\mathbf{w}=(w_0,\dots,w_{d-1})\in\mathbb{N}^d$. The polynomial $\widetilde{P}_{\mathbf{w}}\in\mathbb{R}[X]$ is defined by
\[
\widetilde{P}_{\mathbf{w}}(X)\coloneq (X-1)\sum_{j=0}^{d-1} w_j X^{\,j}\;-\;X^{d-1}.
\] -/)
  (title := /-- The polynomial $\widetilde{P}_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def p_w_tilde (d : ℕ) (w : Fin d → ℕ) : Polynomial ℝ :=
  (Polynomial.X - Polynomial.C 1) *
      (∑ j : Fin d, (Polynomial.C (w j : ℝ)) * Polynomial.X ^ (j : ℕ))
    - Polynomial.X ^ (d - 1)

@[blueprint "lem:p-w-tilde-largest-positive-root"
  (statement := /-- Fix an integer $d\ge 1$ and $\mathbf{w}=(w_0,\dots,w_{d-1})\in\mathbb{N}^d$ with $w_{d-1}\ge 1$. Then $\widetilde{P}_{\mathbf{w}}$ (\cref{def:p-w-tilde}) has a largest positive real root, which lies in the open interval $(1,\infty)$. -/)
  (proof := /-- Since $\widetilde{P}_{\mathbf{w}}(1)=-1<0$ and the leading coefficient of $\widetilde{P}_{\mathbf{w}}$ is $w_{d-1}\ge 1>0$, the polynomial $\widetilde{P}_{\mathbf{w}}$ is eventually positive. By the intermediate value theorem it has at least one real root in $(1,\infty)$, and since the set of real roots is finite it admits a largest element, which lies in $(1,\infty)$. -/)
  (title := /-- Largest positive root of $\widetilde{P}_{\mathbf{w}}$ -/)
  (latexEnv := "lemma")]
lemma p_w_tilde_largest_positive_root (d : ℕ) (hd : 0 < d) (w : Fin d → ℕ)
    (hw : 1 ≤ w ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩) :
    ∃ x : ℝ, 1 < x ∧ Polynomial.eval x (p_w_tilde d w) = 0 ∧
      ∀ y : ℝ, 0 < y → Polynomial.eval y (p_w_tilde d w) = 0 → y ≤ x := by
  sorry

@[blueprint "def:c-w-tilde"
  (statement := /-- Fix an integer $d\ge 1$ and $\mathbf{w}=(w_0,\dots,w_{d-1})\in\mathbb{N}^d$ with $w_{d-1}\ge 1$. The quantity $\tilde{c}_{\mathbf{w}}\in(1,\infty)$ is defined to be the largest positive real root of $\widetilde{P}_{\mathbf{w}}$ (\cref{def:p-w-tilde}); its existence is \cref{lem:p-w-tilde-largest-positive-root}. For inadmissible input we set $\tilde{c}_{\mathbf{w}}\coloneq 2$ as a harmless default. -/)
  (title := /-- The exponent $\tilde{c}_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def c_w_tilde (d : ℕ) (w : Fin d → ℕ) : ℝ :=
  if h : ∃ x : ℝ, 1 < x ∧ Polynomial.eval x (p_w_tilde d w) = 0 ∧
                 ∀ y : ℝ, 0 < y → Polynomial.eval y (p_w_tilde d w) = 0 → y ≤ x then
    Classical.choose h
  else
    2

@[blueprint "lem:c-w-tilde-spec"
  (statement := /-- Fix an integer $d\ge 1$ and $\mathbf{w}=(w_0,\dots,w_{d-1})\in\mathbb{N}^d$ with $w_{d-1}\ge 1$. The number $\tilde{c}_{\mathbf{w}}$ (\cref{def:c-w-tilde}) satisfies $\tilde{c}_{\mathbf{w}}>1$ and is the largest positive real root of $\widetilde{P}_{\mathbf{w}}$: $\widetilde{P}_{\mathbf{w}}(\tilde{c}_{\mathbf{w}})=0$ and every positive real root $y$ of $\widetilde{P}_{\mathbf{w}}$ satisfies $y\le\tilde{c}_{\mathbf{w}}$. -/)
  (proof := /-- By \cref{lem:p-w-tilde-largest-positive-root} there exists an $x_0\in(1,\infty)$ that is the largest positive root of $\widetilde{P}_{\mathbf{w}}$. Hence the existential in \cref{def:c-w-tilde} is satisfied, and by Classical choice $\tilde{c}_{\mathbf{w}}$ is a witness, inheriting all three properties. -/)
  (title := /-- $\tilde{c}_{\mathbf{w}}$ is the largest positive root of $\widetilde{P}_{\mathbf{w}}$ -/)
  (latexEnv := "lemma")]
lemma c_w_tilde_spec (d : ℕ) (hd : 0 < d) (w : Fin d → ℕ)
    (hw : 1 ≤ w ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩) :
    1 < c_w_tilde d w ∧ Polynomial.eval (c_w_tilde d w) (p_w_tilde d w) = 0 ∧
      ∀ y : ℝ, 0 < y → Polynomial.eval y (p_w_tilde d w) = 0 →
        y ≤ c_w_tilde d w := by
  sorry_using [p_w_tilde_largest_positive_root]

/-!
## §3. The golden-ratio-type exponent $\psi$
-/

@[blueprint "def:psi"
  (statement := /-- Fix an integer $d\ge 1$. The number $\psi_d\in(1,\infty)$ is defined to be $c_{\mathbf{w}}$ (\cref{def:c-w}) for the constant tuple $\mathbf{w}=(1,1,\dots,1)\in\mathbb{N}^d$. Equivalently, $\psi_d$ is the unique positive real solution to $\psi^d=\psi^{d-1}+1$. -/)
  (title := /-- The exponent $\psi_d$ -/)
  (latexEnv := "definition")]
noncomputable def psi (d : ℕ) : ℝ := c_w d (fun _ => 1)

/-!
## §4. The target series $S_{\mathbf{w}}$
-/

@[blueprint "def:S-w"
  (statement := /-- Fix an integer $d\ge 1$ and $\mathbf{w}=(w_0,\dots,w_{d-1})\in\mathbb{N}^d$, and let $\{a_n\}_{n=1}^{\infty}$ and $\{b_n\}_{n=1}^{\infty}$ be sequences of positive integers. The (possibly divergent) real number
\[
S_{\mathbf{w}}(\{a_n\},\{b_n\})\coloneq\sum_{n=1}^{\infty}\frac{b_n}{a_{n}^{w_0}\,a_{n+1}^{w_1}\,\cdots\,a_{n+d-1}^{w_{d-1}}}
\]
is defined as the unconditional real-valued $\operatorname{tsum}$ of its terms. For sequences for which the series diverges the value is $0$ by Mathlib convention; in all statements below the series will be shown to converge. -/)
  (title := /-- The weighted series $S_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def S_w (d : ℕ) (w : Fin d → ℕ) (a b : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (b n : ℝ) / ∏ j : Fin d, ((a (n + j) : ℝ) ^ (w j : ℕ))

@[blueprint "def:partial-S-w"
  (statement := /-- For $d,\mathbf{w}, \{a_n\},\{b_n\}$ as in \cref{def:S-w} and a natural number $N\ge 0$, the truncated partial sum is
\[ S_{\mathbf{w}}^{[N]}(\{a_n\},\{b_n\})\coloneq\sum_{n=1}^{N}\frac{b_n}{a_{n}^{w_0}\,a_{n+1}^{w_1}\,\cdots\,a_{n+d-1}^{w_{d-1}}}. \]
The corresponding tail is $S_{\mathbf{w}}(\{a_n\},\{b_n\})-S_{\mathbf{w}}^{[N]}(\{a_n\},\{b_n\})$ whenever the series converges. -/)
  (title := /-- Truncated partial sum of $S_{\mathbf{w}}$ -/)
  (latexEnv := "definition")]
noncomputable def partial_S_w (d : ℕ) (w : Fin d → ℕ) (a b : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, (b n : ℝ) / ∏ j : Fin d, ((a (n + j) : ℝ) ^ (w j : ℕ))

/-!
## §5. Auxiliary sequences $\mu_n$, $x_n$, $D_N$
-/

@[blueprint "def:mu-n"
  (statement := /-- Fix a real number $c>0$ and a sequence of positive integers $\{a_n\}_{n=0}^{\infty}$. We define
\[ \mu_n(c;\{a_n\})\coloneq \frac{\log a_n}{c^{\,n}} \qquad(n\in\mathbb{N}). \]
In all applications $c=c_{\mathbf{w}}$ (\cref{def:c-w}). -/)
  (title := /-- The normalized log-sequence $\mu_n$ -/)
  (latexEnv := "definition")]
noncomputable def mu_n (c : ℝ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.log (a n) / c ^ n

@[blueprint "def:x-n"
  (statement := /-- Fix an integer $d\ge 1$, $\mathbf{w}=(w_0,\dots,w_{d-1})\in\mathbb{N}^d$, and a sequence of positive integers $\{a_n\}_{n=0}^{\infty}$. For each $m\in\mathbb{N}$ we set
\[ x_m(d,\mathbf{w};\{a_n\})\coloneq \prod_{j=0}^{d-1} a_{m+j}^{\,w_j}, \]
interpreted as a positive real number. In paper notation this corresponds to $x_{n}=a_{n-d+1}^{w_0}\cdots a_{n}^{w_{d-1}}$ with the substitution $m=n-d+1$. -/)
  (title := /-- The shifted denominator $x_m$ -/)
  (latexEnv := "definition")]
noncomputable def x_n (d : ℕ) (w : Fin d → ℕ) (a : ℕ → ℕ) (m : ℕ) : ℝ :=
  ∏ j : Fin d, ((a (m + j) : ℝ) ^ (w j : ℕ))

@[blueprint "def:D-N"
  (statement := /-- Fix a natural number $W$ and a sequence of positive integers $\{a_n\}_{n=0}^{\infty}$. For each $N\in\mathbb{N}$ we set
\[ D_N(W;\{a_n\})\coloneq \prod_{k=0}^{N-1} a_k^{\,W}, \]
interpreted as a positive real number. In paper notation this corresponds to $D_N=\prod_{k=1}^{N} a_k^{W}$ under the standard $1$-based to $0$-based index shift. -/)
  (title := /-- The common denominator $D_N$ -/)
  (latexEnv := "definition")]
noncomputable def D_N (W : ℕ) (a : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∏ k ∈ Finset.range N, ((a k : ℝ) ^ (W : ℕ))

/-!
## §6. Generic irrationality tools

These three lemmas are classical analytic facts, used in the proof of the
main theorem in a way that is independent of the specific Erdős–Graham data.
-/

@[blueprint "lem:mahler-criterion"
  (statement := /-- Let $\{z_n\}_{n=1}^{\infty}$ be non-negative rational numbers such that $S\coloneq\sum_{n=1}^{\infty} z_n<\infty$ and $z_n>0$ for infinitely many $n\in\mathbb{N}$. Let $\{D_N\}_{N=1}^{\infty}$ be positive integers such that $D_N\sum_{n=1}^{N} z_n\in\mathbb{Z}$ for every $N\in\mathbb{N}$. If the real number $S$ is rational, then
\[ \liminf_{N\to\infty} D_N\Bigl(S-\sum_{n=1}^{N} z_n\Bigr)>0. \]
Contrapositively: if this liminf is $0$, then $S$ is irrational. -/)
  (proof := /-- Write $S=p/q$ in lowest terms with $q\in\mathbb{N}$. Since $D_N\sum_{n=1}^{N} z_n\in\mathbb{Z}$, the number $D_N(S-\sum_{n=1}^{N} z_n)=D_N\cdot S - D_N\sum_{n=1}^{N} z_n$ is a rational whose denominator in lowest terms divides $q$, and it is strictly positive because $z_n>0$ for infinitely many $n$. Therefore its value is at least $1/q>0$, giving the claimed liminf bound. -/)
  (title := /-- Mahler's irrationality criterion -/)
  (latexEnv := "lemma")]
lemma mahler_criterion {z : ℕ → ℚ} (hz_nn : ∀ n, 0 ≤ z n)
    (hz_sum_fin : Summable (fun n => (z n : ℝ)))
    (hz_pos_inf : {n : ℕ | 0 < z n}.Infinite)
    {Dseq : ℕ → ℕ} (hD_pos : ∀ N, 0 < Dseq N)
    (hD_int : ∀ N, ∃ k : ℤ, (Dseq N : ℝ) * ∑ n ∈ Finset.range N, (z n : ℝ) = (k : ℝ))
    (hS_rat : ¬ Irrational (∑' n : ℕ, (z n : ℝ))) :
    0 < Filter.liminf
          (fun N : ℕ => (Dseq N : ℝ) *
              ((∑' n : ℕ, (z n : ℝ)) - ∑ n ∈ Finset.range N, (z n : ℝ)))
          Filter.atTop := by
  sorry

@[blueprint "lem:borel-peak"
  (statement := /-- Let $\{\delta_n\}_{n=0}^{\infty}$ and $\{\mu_n\}_{n=0}^{\infty}$ be positive real sequences with $\sum_{n=0}^{\infty}\delta_n<\infty$ and $\limsup_{n\to\infty}\mu_n=\infty$. Then the set
\[ \mathcal{P}\coloneq\bigl\{m\in\mathbb{N}:\ (1+\delta_m)\,\mu_n<\mu_{m+1}\text{ for all }0\le n\le m\bigr\} \]
is infinite. The quantifier ``for all $n\le m$'' is equivalent to ``$\mu_{m+1}>(1+\delta_m)\max_{n\le m}\mu_n$''. -/)
  (proof := /-- Suppose toward contradiction that $\mathcal{P}$ is finite and let $n_0$ be its largest element. Then for every integer $n\ge n_0+1$ we have $\mu_{n+1}\le (1+\delta_n)\max_{k\le n}\mu_k$, so by induction
\[ \mu_{n+1}\le \mu_{n_0+1}\prod_{k=n_0+1}^{n}(1+\delta_k)\le \mu_{n_0+1}\prod_{k=0}^{\infty}(1+\delta_k). \]
Since $\prod_{k=0}^{\infty}(1+\delta_k)\le\exp\bigl(\sum_{k=0}^{\infty}\delta_k\bigr)<\infty$, this gives a finite upper bound for the whole sequence $\{\mu_n\}$, contradicting $\limsup_{n}\mu_n=\infty$. -/)
  (title := /-- Borel's peak-selection lemma -/)
  (latexEnv := "lemma")]
lemma borel_peak {δ μ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n)
    (hδ_sum : Summable δ) (hμ_pos : ∀ n, 0 < μ n)
    (hμ_limsup : Filter.limsup (fun n => (μ n : EReal)) Filter.atTop = ⊤) :
    {m : ℕ | ∀ n, n ≤ m → (1 + δ m) * μ n < μ (m + 1)}.Infinite := by
  sorry

/-!
## §7. Dyadic decomposition for tail bounds

These two lemmas jointly formalize a single inequality of Erdős (the Vinogradov
notation $\ll$ means ``bounded above by a constant depending only on $\eta,\tau$
times'').
-/

@[blueprint "lem:dyadic-poly"
  (statement := /-- Let $\eta\ge 0$ and $\tau>\eta$. Let $\{x_k\}_{k\ge 1}$ be a monotonically increasing sequence of real numbers with $x_1\ge e$, and let $\{y_k\}_{k\ge 1}$ be real numbers with $0\le y_k\le k^{\eta}$. For any integers $1\le Q<R$ such that $x_k\ge k^{1+\tau}$ for every $k\in[Q,R]$, one has
\[ \sum_{k=Q}^{R}\frac{y_k}{x_k}\le C_{\eta,\tau}\,\frac{1}{x_{Q}^{(\tau-\eta)/(1+\tau)}} \]
for a constant $C_{\eta,\tau}$ that depends only on $\eta$ and $\tau$. -/)
  (proof := /-- Partition $[Q,R]$ into dyadic blocks $I(j)\coloneq\{k\in[Q,R]:\ 2^j x_Q\le x_k\le 2^{j+1}x_Q\}$ for $j\ge 0$; these cover $[Q,R]$ since $\{x_k\}$ is increasing. Then
\[ \sum_{k=Q}^{R}\frac{y_k}{x_k}\le\sum_{j\ge 0}\frac{\sum_{k\in I(j)} y_k}{2^{\,j}x_Q}. \]
If $k\in I(j)$, then $y_k^{1+\tau}\le k^{(1+\tau)\eta}\le x_k^{\,\eta}\le(2^{j+1}x_Q)^{\eta}$, whence $\#I(j)\le(2^{j+1}x_Q)^{1/(1+\tau)}$ and $\sum_{k\in I(j)} y_k\le (2^{j+1}x_Q)^{(1+\eta)/(1+\tau)}$. Substituting and using $\tau>\eta$ gives a convergent geometric sum bounded by $C_{\eta,\tau}\,x_Q^{-(\tau-\eta)/(1+\tau)}$. -/)
  (title := /-- Dyadic tail bound, polynomial regime -/)
  (latexEnv := "lemma")]
lemma dyadic_poly {x y : ℕ → ℝ} (η τ : ℝ) (hη : 0 ≤ η) (hτ : η < τ)
    (hx_mono : Monotone x) (hx_ge_e : Real.exp 1 ≤ x 1)
    (hy_nn : ∀ k, 0 ≤ y k) (hy_bound : ∀ k, y k ≤ (k : ℝ) ^ η)
    {Q R : ℕ} (hQ : 1 ≤ Q) (hQR : Q < R)
    (hxk : ∀ k, Q ≤ k → k ≤ R → (k : ℝ) ^ (1 + τ) ≤ x k) :
    ∃ C : ℝ, 0 < C ∧
      (∑ k ∈ Finset.Icc Q R, y k / x k) ≤
        C * (1 / (x Q) ^ ((τ - η) / (1 + τ))) := by
  sorry

@[blueprint "lem:dyadic-exp"
  (statement := /-- Let $\eta\ge 0$. Let $\{x_k\}_{k\ge 1}$ be a monotonically increasing sequence of real numbers with $x_1\ge e$, and let $\{y_k\}_{k\ge 1}$ be real numbers with $0\le y_k\le k^{\eta}$. For any integers $1\le Q<R$ such that $x_k\ge e^{\,k}$ for every $k\in[Q,R]$, one has
\[ \sum_{k=Q}^{R}\frac{y_k}{x_k}\le C_{\eta}\,\frac{(\log x_Q)^{1+\eta}}{x_Q} \]
for a constant $C_{\eta}$ that depends only on $\eta$. -/)
  (proof := /-- Using the dyadic blocks $I(j)=\{k\in[Q,R]:\ 2^{j}x_Q\le x_k\le 2^{j+1}x_Q\}$ of the previous lemma and the bound $e^{k}\le x_k\le 2^{j+1}x_Q$ for $k\in I(j)$, we have $k\le\log(2^{j+1}x_Q)\ll j+\log x_Q$, so $y_k\le k^{\eta}\ll(j+\log x_Q)^{\eta}$ and $\#I(j)\ll j+\log x_Q$, whence $\sum_{k\in I(j)} y_k\ll(j+\log x_Q)^{1+\eta}$. Summation over $j\ge 0$ with the weight $2^{-j}$ gives
\[ \sum_{k=Q}^{R}\frac{y_k}{x_k}\ll\sum_{j\ge 0}\frac{(j+\log x_Q)^{1+\eta}}{2^{j}x_Q}\ll\frac{(\log x_Q)^{1+\eta}}{x_Q}, \]
using the standard fact $\sum_{j\ge 0}(j+L)^{1+\eta}/2^{j}\ll L^{1+\eta}$ for $L\ge 1$. -/)
  (title := /-- Dyadic tail bound, exponential regime -/)
  (latexEnv := "lemma")]
lemma dyadic_exp {x y : ℕ → ℝ} (η : ℝ) (hη : 0 ≤ η)
    (hx_mono : Monotone x) (hx_ge_e : Real.exp 1 ≤ x 1)
    (hy_nn : ∀ k, 0 ≤ y k) (hy_bound : ∀ k, y k ≤ (k : ℝ) ^ η)
    {Q R : ℕ} (hQ : 1 ≤ Q) (hQR : Q < R)
    (hxk : ∀ k, Q ≤ k → k ≤ R → Real.exp (k : ℝ) ≤ x k) :
    ∃ C : ℝ, 0 < C ∧
      (∑ k ∈ Finset.Icc Q R, y k / x k) ≤
        C * ((Real.log (x Q)) ^ (1 + η : ℝ) / x Q) := by
  sorry

/-!
## §8. The local-peak inequality

This is the central analytic input tying $c_{\mathbf{w}}$ to the dyadic estimate.
It makes essential use of the defining equation $W c^{d-1}=(c-1)\sum_j w_j c^{\,j}$.
-/

@[blueprint "lem:local-peak"
  (statement := /-- Fix an integer $d\ge 1$, $\mathbf{w}=(w_0,\dots,w_{d-1})\in\mathbb{N}^d$ with $w_{d-1}\ge 1$, and let $c\coloneq c_{\mathbf{w}}$ (\cref{def:c-w}), $W\coloneq\max\{w_0,\dots,w_{d-1}\}$. Let $\{a_n\}_{n=0}^{\infty}$ be a sequence of positive integers, and let $\mu_n\coloneq\mu_n(c;\{a_n\})$ and $x_m\coloneq x_m(d,\mathbf{w};\{a_n\})$ (\cref{def:mu-n}, \cref{def:x-n}). Suppose $P$ and $Q$ are integers with $P+d-2\le Q$ and
\[ \mu_{Q+1}>\Bigl(1+\frac{1}{Q^{2}}\Bigr)\,\max_{P\le k\le Q}\mu_{k}. \]
Then
\[ \frac{\bigl(a_{P}\,a_{P+1}\,\cdots\,a_{Q}\bigr)^{W}}{x_{Q-d+2}}\;\le\;\Bigl(\frac{1}{a_{\,Q+1}}\Bigr)^{1/(Q^{2}+1)}. \]
(Here the appearance of $x_{Q-d+2}$ corresponds to the paper's $x_{Q+1}$ in the shifted indexing of \cref{def:x-n}.) -/)
  (proof := /-- Set $Q_0\coloneq Q-d+2$, so that $Q_0\ge P$ by hypothesis. Since $c=c_{\mathbf{w}}$ is a root of $P_{\mathbf{w}}$ with $c>1$ by \cref{lem:c-w-spec}, we have $W c^{d-1}=(c-1)\sum_{j=0}^{d-1} w_j c^{\,j}$, from which
\[ W\sum_{k=P}^{Q}c^{k}\;\le\;W\sum_{k=1}^{Q}c^{k}\;\le\;\frac{W c^{Q+1}}{c-1}\;=\;c^{Q_0}\sum_{j=0}^{d-1} w_j c^{\,j}. \]
Combining this with the definition of $\mu_k$ and the peak hypothesis,
\[ \begin{aligned}
\log\frac{(a_P\cdots a_Q)^{W}}{x_{Q_0}}
&= W\sum_{k=P}^{Q} c^{k}\mu_k - \sum_{k=Q_0}^{Q+1} w_{k-Q_0}\,c^{k}\mu_k \\
&= \sum_{k=P}^{Q_0-1} W c^{k}\mu_k + \sum_{k=Q_0}^{Q}(W-w_{k-Q_0})\,c^{k}\mu_k - w_{d-1}\,c^{Q+1}\mu_{Q+1} \\
&\le \frac{\mu_{Q+1}}{1+1/Q^{2}}\Bigl(W\sum_{k=P}^{Q}c^{k}-c^{Q_0}\sum_{j=0}^{d-2} w_j c^{\,j}\Bigr)-w_{d-1}\,c^{Q+1}\mu_{Q+1} \\
&\le\frac{-(1/Q^{2})\,\mu_{Q+1}}{1+1/Q^{2}}\,w_{d-1}\,c^{Q+1}\;\le\;-\frac{c^{Q+1}\mu_{Q+1}}{Q^{2}+1}.
\end{aligned} \]
Exponentiating and using $c^{Q+1}\mu_{Q+1}=\log a_{Q+1}$ yields the claim. -/)
  (title := /-- Local-peak inequality for $c_{\mathbf{w}}$ -/)
  (latexEnv := "lemma")]
lemma local_peak (d : ℕ) (hd : 0 < d) (w : Fin d → ℕ)
    (hw : 1 ≤ w ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩)
    (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n)
    {P Q : ℕ} (hPQ : P + d - 2 ≤ Q)
    (hpeak : ∀ k, P ≤ k → k ≤ Q →
      (1 + (1 : ℝ) / (Q : ℝ) ^ 2) * mu_n (c_w d w) a k < mu_n (c_w d w) a (Q + 1)) :
    (∏ k ∈ Finset.Icc P Q, ((a k : ℝ) ^
        ((Finset.univ : Finset (Fin d)).sup w : ℕ))) /
      x_n d w a (Q - d + 2) ≤
      (1 / (a (Q + 1) : ℝ)) ^ ((1 : ℝ) / ((Q : ℝ) ^ 2 + 1)) := by
  sorry_using [c_w_spec]

/-!
## §9. The three cases of Proposition 2.5

We split the proof of $\liminf_{N\to\infty} D_N r_N=0$ into the three cases
(A), (B), (C) as in Erdős–Graham's original argument. Each case is stated
with its own analytic hypothesis, enabling independent repair.
-/

@[blueprint "lem:prop-case-a"
  (statement := /-- Fix an integer $d\ge 1$ and $\mathbf{w}=(w_0,\dots,w_{d-1})\in\mathbb{N}^d$ with $w_{d-1}\ge 1$. Let $W\coloneq\max\{w_0,\dots,w_{d-1}\}$ and $c\coloneq c_{\mathbf{w}}$ (\cref{def:c-w}). Let $\{a_n\}_{n=0}^{\infty}$ and $\{b_n\}_{n=0}^{\infty}$ be sequences of positive integers with $\{a_n\}$ monotonically increasing, and assume that there exist real numbers $0<\eta<\tau$ such that $b_n\le n^{\eta}$ and $x_n(d,\mathbf{w};\{a_n\})\ge (n+1)^{1+\tau}$ for every $n\ge 0$ (\cref{def:x-n}), and $\limsup_{n\to\infty}\mu_n(c;\{a_n\})=\infty$ (\cref{def:mu-n}). Set $\alpha\coloneq (\tau-\eta)/(1+\tau)$ and $M\coloneq\lceil 2/\alpha\rceil$. If $x_{N+1}\ge D_N^{M}$ for infinitely many $N\in\mathbb{N}$ (\cref{def:D-N}), then
\[ \liminf_{N\to\infty} D_N\cdot\bigl(S_{\mathbf{w}}(\{a_n\},\{b_n\})-S_{\mathbf{w}}^{[N]}(\{a_n\},\{b_n\})\bigr)=0. \]
(Here $S_{\mathbf{w}}$ is as in \cref{def:S-w}, $S_{\mathbf{w}}^{[N]}$ as in \cref{def:partial-S-w}.) -/)
  (proof := /-- Apply \cref{lem:dyadic-poly} to the tail sum with $Q=N+1$ and let $R\to\infty$; the hypotheses on $\{b_n\}$ and $\{x_n\}$ yield
\[ r_N=\sum_{n=N+1}^{\infty}\frac{b_{n-d+1}}{x_n}\;\ll\;\frac{1}{x_{N+1}^{\,\alpha}}. \]
On the subsequence $x_{N+1}\ge D_N^{M}$, this gives
\[ D_N\,r_N\;\ll\;\frac{D_N}{x_{N+1}^{\,\alpha}}\;\le\;\frac{x_{N+1}^{1/M}}{x_{N+1}^{\,\alpha}}\;=\;x_{N+1}^{\,1/M-\alpha}. \]
Since $1/M\le \alpha/2<\alpha$ and $x_{N+1}\to\infty$, the exponent is negative and the expression tends to $0$ along the subsequence, proving $\liminf_{N}D_N r_N=0$. -/)
  (title := /-- Case (A) of Proposition 2.5 -/)
  (latexEnv := "lemma")]
lemma prop_case_a (d : ℕ) (hd : 0 < d) (w : Fin d → ℕ)
    (hw : 1 ≤ w ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩)
    (a b : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
    (ha_mono : Monotone a)
    {η τ : ℝ} (hη_pos : 0 < η) (hητ : η < τ)
    (hbn : ∀ n, (b n : ℝ) ≤ (n : ℝ) ^ η)
    (hxn : ∀ n, ((n + 1 : ℕ) : ℝ) ^ (1 + τ) ≤ x_n d w a n)
    (hlimsup : Filter.limsup (fun n => (mu_n (c_w d w) a n : EReal)) Filter.atTop = ⊤)
    (M : ℕ) (hM : 2 * (1 + τ) ≤ M * (τ - η))
    (hcaseA : {N : ℕ | (D_N ((Finset.univ : Finset (Fin d)).sup w) a N) ^ M ≤
        x_n d w a (N + 1)}.Infinite) :
    Filter.liminf
        (fun N : ℕ =>
          D_N ((Finset.univ : Finset (Fin d)).sup w) a N *
            (S_w d w a b - partial_S_w d w a b N))
        Filter.atTop = 0 := by
  sorry_using [dyadic_poly]

@[blueprint "lem:prop-case-b"
  (statement := /-- Under the standing hypotheses of \cref{lem:prop-case-a} (on $d$, $\mathbf{w}$, $\{a_n\}$, $\{b_n\}$, $\eta$, $\tau$), suppose additionally that
\[ a_n\ge e^{\,n}\qquad\text{for every }n\in\mathbb{N}. \]
Then $\liminf_{N\to\infty} D_N\cdot\bigl(S_{\mathbf{w}}(\{a_n\},\{b_n\})-S_{\mathbf{w}}^{[N]}(\{a_n\},\{b_n\})\bigr)=0$. -/)
  (proof := /-- By \cref{lem:borel-peak} applied with $\mu_n\coloneq\mu_n(c;\{a_n\})$ and $\delta_n\coloneq 1/n^{2}$, the peak set
\[ \mathcal{P}=\{m:\mu_{m+1}>(1+\delta_m)\max_{k\le m}\mu_k\} \]
is infinite. Take any large $N\in\mathcal{P}$. Since $x_n\ge a_n^{w_{d-1}}\ge a_n\ge e^{\,n}$, \cref{lem:dyadic-exp} applied with $Q=N+1$ and $R\to\infty$ yields
\[ r_N\;\ll\;\frac{(\log x_{N+1})^{1+\eta}}{x_{N+1}}. \]
Applying \cref{lem:local-peak} with $P=1$ and $Q=N$ gives $D_N/x_{N+1}\le (1/a_{N+1})^{1/(N^{2}+1)}$. Combining,
\[ \log(D_N r_N)\le -\frac{\log a_{N+1}}{N^{2}+1}+(1+\eta)\log\log x_{N+1}+O(1). \]
Using $x_{N+1}\le a_{N+1}^{\sum_i w_i}$ and $\log a_{N+1}=c^{N+1}\mu_{N+1}$, we obtain $\log\log x_{N+1}\ll N+\log\mu_{N+1}$, so
\[ \log(D_N r_N)\le -\frac{c^{N+1}\mu_{N+1}}{N^{2}+1}+O(N)+O(\log\mu_{N+1}). \]
Along $\mathcal{P}$ we have $\mu_{N+1}\to\infty$ and $c>1$, hence this tends to $-\infty$, giving $D_N r_N\to 0$ on this subsequence. -/)
  (title := /-- Case (B) of Proposition 2.5 -/)
  (latexEnv := "lemma")]
lemma prop_case_b (d : ℕ) (hd : 0 < d) (w : Fin d → ℕ)
    (hw : 1 ≤ w ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩)
    (a b : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
    (ha_mono : Monotone a)
    {η τ : ℝ} (hη_pos : 0 < η) (hητ : η < τ)
    (hbn : ∀ n, (b n : ℝ) ≤ (n : ℝ) ^ η)
    (hxn : ∀ n, ((n + 1 : ℕ) : ℝ) ^ (1 + τ) ≤ x_n d w a n)
    (hlimsup : Filter.limsup (fun n => (mu_n (c_w d w) a n : EReal)) Filter.atTop = ⊤)
    (hcaseB : ∀ n : ℕ, Real.exp (n : ℝ) ≤ (a n : ℝ)) :
    Filter.liminf
        (fun N : ℕ =>
          D_N ((Finset.univ : Finset (Fin d)).sup w) a N *
            (S_w d w a b - partial_S_w d w a b N))
        Filter.atTop = 0 := by
  sorry_using [borel_peak, dyadic_exp, local_peak]

@[blueprint "lem:prop-case-c"
  (statement := /-- Under the standing hypotheses of \cref{lem:prop-case-a}, and with $M,W,c$ as there, suppose additionally that
\begin{enumerate}
\item $x_{n+1}<D_n^{M}$ for every sufficiently large $n\in\mathbb{N}$;
\item $a_n<e^{\,n}$ for infinitely many $n\in\mathbb{N}$.
\end{enumerate}
Then $\liminf_{N\to\infty} D_N\cdot\bigl(S_{\mathbf{w}}(\{a_n\},\{b_n\})-S_{\mathbf{w}}^{[N]}(\{a_n\},\{b_n\})\bigr)=0$. -/)
  (proof := /-- Set $A\coloneq\max\{MW+1,\prod_{n\ge 1}(1+\delta_n),W\sup_{x\ge 1}x^{2}/c^{x}\}$ where $\delta_n=1/n^{2}$. From $x_{n+1}<D_n^{M}$ and $a_{n+1}\le x_{n+1}$ we deduce $D_{n+1}\le D_n^{MW+1}$, whence $D_{n+k}\le D_n^{A^{k}}$ for $k\ge 1$.

By \cref{lem:borel-peak} applied to $\mu_n$ and $\delta_n$, the peak set $\mathcal{P}$ is infinite. Take $R\in\mathcal{P}$ sufficiently large with $c^{R+1}>R+1$ and $\mu_{R+1}>1$. Since $\log a_{R+1}=c^{R+1}\mu_{R+1}>R+1$, i.e., $a_{R+1}>e^{R+1}$, we may choose $P=P(R)<R$ to be the largest index with $a_P<e^{P}$; this exists by hypothesis (2). Then $a_n\ge e^{\,n}$ for $n\in[P+1,R+1]$, and $D_P\le a_P^{PW}\le e^{P^{2}W}$. Iterating,
\[ D_{P+k}\le D_P^{A^{k}}\le e^{P^{2}W A^{k}},\qquad \mu_{P+k}=\frac{\log a_{P+k}}{c^{P+k}}\le \frac{P^{2}W}{c^{P}}\Bigl(\frac{A}{c}\Bigr)^{k}\le A^{k+1}\quad(k\ge 1). \]
In particular $\mu_{R+1}\le A^{R-P+2}$, so $\mu_{R+1}\to\infty$ along $\mathcal{P}$ forces $R-P(R)\to\infty$; hence we may assume $R-P>d$.

Let $\mathcal{P}^{*}=\{m\in[P+d,R]:\mu_{m+1}>1\text{ and }\mu_{m+1}>(1+\delta_m)\max_{P\le k\le m}\mu_k\}\neq\emptyset$ (it contains $R$), and let $Q=Q(R)$ be its minimum. By minimality of $Q$ and the definition of $\mathcal{P}^{*}$,
\[ \max_{P\le k\le Q}\mu_k\le A^{d+2},\quad\mu_{Q+1}>(1+\delta_Q)\max_{P\le k\le Q}\mu_k,\quad\mu_{Q+1}>1. \]
Split $D_Q r_Q=\Sigma_1(R)+\Sigma_2(R)$ with $\Sigma_1(R)=D_Q\sum_{k=Q+1}^{R} y_k/x_k$ and $\Sigma_2(R)=D_Q\sum_{k=R+1}^{\infty} y_k/x_k$.

\emph{Estimate for $\Sigma_1(R)$.} By (1), $a_n\ge e^{\,n}$ on $[P+1,R+1]$, so \cref{lem:dyadic-exp} applies with $Q'=Q+1$, giving $\Sigma_1(R)\ll D_Q(\log x_{Q+1})^{1+\eta}/x_{Q+1}$. By \cref{lem:local-peak} (with the chosen $P$ and $Q$) combined with $D_Q/D_P\le\exp(W\sum_{P+1}^{Q}c^{k}\mu_k)$ and $\log D_P\le P^{2}W$:
\[ \log\frac{D_Q}{x_{Q+1}}\le-\frac{c^{Q+1}\mu_{Q+1}}{Q^{2}+1}+P^{2}W. \]
Using $\mu_{Q+1}\le A^{Q-P+2}$ and $x_{Q+1}\le a_{Q+1}^{\sum_i w_i}$ gives $\log\log x_{Q+1}\ll Q$, so $\log\Sigma_1(R)\le-c^{Q+1}/(Q^{2}+1)+O(Q^{2})\to-\infty$ as $R\to\infty$ along $\mathcal{P}$ (since $Q=Q(R)\to\infty$).

\emph{Estimate for $\Sigma_2(R)$.} By the tail bound $b_n\le n^{\eta}$ and $x_n\ge n^{1+\tau}$ we apply \cref{lem:dyadic-poly} with $Q'=R+1$: $\sum_{k=R+1}^{\infty} y_k/x_k\ll x_{R+1}^{-\alpha}$. Combined with $\log(D_Q/D_P)\ll W A^{d+2}\sum_{k=P+1}^{Q}c^{k}=O(c^{R})$ and $\log D_P\le P^{2}W$, $\log\Sigma_2(R)\le c^{R+1}(-\alpha\mu_{R+1}+O(1))\to-\infty$ along $\mathcal{P}$.

Hence $D_Q r_Q\to 0$ along $R\in\mathcal{P}$, and since $Q=Q(R)\to\infty$, the conclusion follows. -/)
  (title := /-- Case (C) of Proposition 2.5 -/)
  (latexEnv := "lemma")]
lemma prop_case_c (d : ℕ) (hd : 0 < d) (w : Fin d → ℕ)
    (hw : 1 ≤ w ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩)
    (a b : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
    (ha_mono : Monotone a)
    {η τ : ℝ} (hη_pos : 0 < η) (hητ : η < τ)
    (hbn : ∀ n, (b n : ℝ) ≤ (n : ℝ) ^ η)
    (hxn : ∀ n, ((n + 1 : ℕ) : ℝ) ^ (1 + τ) ≤ x_n d w a n)
    (hlimsup : Filter.limsup (fun n => (mu_n (c_w d w) a n : EReal)) Filter.atTop = ⊤)
    (M : ℕ) (hM : 2 * (1 + τ) ≤ M * (τ - η))
    (hcaseC1 : ∃ N₀, ∀ n, N₀ ≤ n →
        x_n d w a (n + 1) < (D_N ((Finset.univ : Finset (Fin d)).sup w) a n) ^ M)
    (hcaseC2 : {n : ℕ | (a n : ℝ) < Real.exp (n : ℝ)}.Infinite) :
    Filter.liminf
        (fun N : ℕ =>
          D_N ((Finset.univ : Finset (Fin d)).sup w) a N *
            (S_w d w a b - partial_S_w d w a b N))
        Filter.atTop = 0 := by
  sorry_using [borel_peak, dyadic_poly, dyadic_exp, local_peak]

/-!
## §10. The proposition $\liminf_{N\to\infty} D_N r_N=0$

This is the analytic heart of \cref{thm:erdos1051-gen}. The proof dispatches
on the three cases above. It is flagged with `hasProof := false` because
the paper's case split is not literally exhaustive: the intermediate regime
where ``$a_n\ge e^{\,n}$ holds for all sufficiently large but not every $n$''
is not assigned to any of \cref{lem:prop-case-a,lem:prop-case-b,lem:prop-case-c}
as they are stated. (The Case (B) argument goes through unchanged in that
regime, but the paper does not route this explicitly, and per the ``No
mathematical repair'' boundary we record the gap rather than patching.)
-/

@[blueprint "lem:liminf-zero"
  (statement := /-- Fix an integer $d\ge 1$ and $\mathbf{w}=(w_0,\dots,w_{d-1})\in\mathbb{N}^d$ with $w_{d-1}\ge 1$. Let $\{a_n\}_{n=0}^{\infty}$ and $\{b_n\}_{n=0}^{\infty}$ be sequences of positive integers with $\{a_n\}$ monotonically increasing. Assume there exist real numbers $0<\eta<\tau$ with $b_n\le n^{\eta}$ and $x_n(d,\mathbf{w};\{a_n\})\ge(n+1)^{1+\tau}$ for every $n\in\mathbb{N}$, and that $\limsup_{n\to\infty}\mu_n(c_{\mathbf{w}};\{a_n\})=\infty$. Then
\[ \liminf_{N\to\infty} D_N\cdot\bigl(S_{\mathbf{w}}(\{a_n\},\{b_n\})-S_{\mathbf{w}}^{[N]}(\{a_n\},\{b_n\})\bigr)=0. \] -/)
  (proof := /-- Set $\alpha\coloneq(\tau-\eta)/(1+\tau)>0$ and $M\coloneq\lceil 2/\alpha\rceil$. We distinguish three cases following the paper.

\emph{Case (A).} There exist infinitely many $N$ such that $x_{N+1}\ge D_N^{M}$. Apply \cref{lem:prop-case-a}.

\emph{Case (B).} For every $n$, $a_n\ge e^{\,n}$. Apply \cref{lem:prop-case-b}.

\emph{Case (C).} Neither (A) nor (B) holds, in which case $x_{n+1}<D_n^{M}$ for every sufficiently large $n$ and $a_n<e^{\,n}$ for infinitely many $n$. Apply \cref{lem:prop-case-c}.

Since these three cases are taken to exhaust the possibilities, the result follows from the three lemmas. -/)
  (title := /-- Proposition 2.5: $\liminf_{N} D_N r_N=0$ -/)
  (latexEnv := "lemma")
  (hasProof := false)]
lemma liminf_zero (d : ℕ) (hd : 0 < d) (w : Fin d → ℕ)
    (hw : 1 ≤ w ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩)
    (a b : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
    (ha_mono : Monotone a)
    {η τ : ℝ} (hη_pos : 0 < η) (hητ : η < τ)
    (hbn : ∀ n, (b n : ℝ) ≤ (n : ℝ) ^ η)
    (hxn : ∀ n, ((n + 1 : ℕ) : ℝ) ^ (1 + τ) ≤ x_n d w a n)
    (hlimsup : Filter.limsup (fun n => (mu_n (c_w d w) a n : EReal)) Filter.atTop = ⊤) :
    Filter.liminf
        (fun N : ℕ =>
          D_N ((Finset.univ : Finset (Fin d)).sup w) a N *
            (S_w d w a b - partial_S_w d w a b N))
        Filter.atTop = 0 := by
  sorry_using [prop_case_a, prop_case_b, prop_case_c]

/-!
## §11. Theorem $\mathrm{T}_{\mathrm{gen}}$: irrationality of $S_{\mathbf{w}}$
-/

@[blueprint "thm:erdos1051-gen"
  (statement := /-- Fix an integer $d\ge 1$ and a tuple $\mathbf{w}=(w_0,w_1,\dots,w_{d-1})\in\mathbb{N}^d$ with $w_{d-1}\ge 1$. Let $\{a_n\}_{n=0}^{\infty}$ and $\{b_n\}_{n=0}^{\infty}$ be sequences of positive integers with $\{a_n\}$ monotonically increasing. Assume that there exist real numbers $0<\eta<\tau$ with
\[ b_n\le n^{\eta}\quad\text{and}\quad a_n^{w_0}a_{n+1}^{w_1}\cdots a_{n+d-1}^{w_{d-1}}\ge n^{1+\tau}\qquad\text{for every }n\ge 1, \]
and that
\[ \limsup_{n\to\infty}a_n^{1/c_{\mathbf{w}}^{\,n}}=\infty. \]
Then the real number $S_{\mathbf{w}}(\{a_n\},\{b_n\})$ (\cref{def:S-w}) is irrational. -/)
  (proof := /-- Set $z_n\coloneq b_{n-d+1}/x_n$ for $n\ge d$ and $z_n\coloneq 0$ otherwise, which is a non-negative rational with infinitely many positive entries. By \cref{lem:liminf-zero} we have $\liminf_{N\to\infty}D_N\,r_N=0$, where $r_N$ is the tail of the series. Each of $x_d,\dots,x_N$ divides $D_N$ by the definitions (\cref{def:x-n}, \cref{def:D-N}), so $D_N\sum_{n=1}^{N} z_n\in\mathbb{Z}$. By \cref{lem:mahler-criterion}, the condition $\liminf_{N\to\infty}D_N(S-\sum_{n=1}^{N} z_n)=0$ forces $S=S_{\mathbf{w}}(\{a_n\},\{b_n\})$ to be irrational. -/)
  (title := /-- Theorem $\mathrm{T}_{\mathrm{gen}}$: general irrationality of weighted series -/)
  (latexEnv := "theorem")]
theorem erdos1051_gen (d : ℕ) (hd : 0 < d) (w : Fin d → ℕ)
    (hw : 1 ≤ w ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩)
    (a b : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
    (ha_mono : Monotone a)
    {η τ : ℝ} (hη_pos : 0 < η) (hητ : η < τ)
    (hbn : ∀ n, (b n : ℝ) ≤ (n : ℝ) ^ η)
    (hxn : ∀ n, ((n + 1 : ℕ) : ℝ) ^ (1 + τ) ≤ x_n d w a n)
    (hlimsup :
      Filter.limsup
          (fun n : ℕ => (((a n : ℝ) ^ ((1 : ℝ) / (c_w d w) ^ n) : ℝ) : EReal))
          Filter.atTop = ⊤) :
    Irrational (S_w d w a b) := by
  sorry_using [mahler_criterion, liminf_zero]

/-!
## §12. Theorem $\mathrm{T}_{\mathrm{sharp}}$, Part (1): the $\psi$-threshold
-/

@[blueprint "thm:erdos1051-sharp-t1"
  (statement := /-- Fix a positive integer $d$ and let $\psi_d>1$ be the unique positive solution of $\psi^d=\psi^{d-1}+1$ (\cref{def:psi}). If $\{a_n\}_{n=1}^{\infty}$ is a monotonically increasing sequence of positive integers satisfying
\[ \lim_{n\to\infty} a_n^{1/\psi_d^{\,n}}=\infty, \]
then the series
\[ \sum_{n=1}^{\infty}\frac{1}{a_n\,a_{n+1}\,\cdots\,a_{n+d-1}} \]
is an irrational real number. -/)
  (proof := /-- Set $\mathbf{w}\coloneq(1,1,\dots,1)\in\mathbb{N}^d$, so that $w_{d-1}=1$, $W=1$, and $P_{\mathbf{w}}(x)=(x-1)(1+x+\cdots+x^{d-1})-x^{d-1}=x^{d}-x^{d-1}-1$. Therefore $\psi_d=c_{\mathbf{w}}$ by \cref{def:psi} and \cref{def:c-w}. The hypothesis $\lim a_n^{1/\psi_d^n}=\infty$ is stronger than $\limsup a_n^{1/c_{\mathbf{w}}^{\,n}}=\infty$.

Since $\{a_n\}$ is monotonically increasing with $a_1\ge 1$ (positive integers), by induction $a_n\ge n$. Consequently, for every $n\ge 1$,
\[ a_n^{w_0}a_{n+1}^{w_1}\cdots a_{n+d-1}^{w_{d-1}}=a_n a_{n+1}\cdots a_{n+d-1}\ge n^{d}\ge n^{2}. \]
Choosing $\eta=1/4$ and $\tau=1$ and setting $b_n\coloneq 1$, the hypothesis $b_n\le n^{\eta}$ holds for every $n\ge 1$ and the $n^{1+\tau}=n^{2}$ bound is satisfied. All hypotheses of \cref{thm:erdos1051-gen} are therefore met, and we conclude that $S_{\mathbf{w}}(\{a_n\},\{1\}_{n})=\sum_{n=1}^{\infty}1/(a_n\cdots a_{n+d-1})$ is irrational. -/)
  (title := /-- Sharp $\psi$-threshold (positive side) -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_t1 (d : ℕ) (hd : 0 < d) (a : ℕ → ℕ)
    (ha_pos : ∀ n, 0 < a n) (ha_mono : Monotone a)
    (hlim : Filter.Tendsto
        (fun n : ℕ => ((a n : ℝ) ^ ((1 : ℝ) / (psi d) ^ n) : ℝ))
        Filter.atTop Filter.atTop) :
    Irrational (S_w d (fun _ : Fin d => (1 : ℕ)) a (fun _ => 1)) := by
  sorry_using [erdos1051_gen]

/-!
## §13. The construction (negative direction)

The following auxiliary lemma is the combinatorial heart of Theorem~1.3 of
the paper (the negative counterpart of $\mathrm{T}_{\mathrm{gen}}$), and
used only to prove $\mathrm{T}_{\mathrm{sharp}}$, Part (2).
-/

@[blueprint "lem:negative"
  (statement := /-- Fix a positive integer $d$ and a tuple $\mathbf{w}=(w_0,\dots,w_{d-1})\in\mathbb{N}^d$ with $w_{d-1}\ge 1$. Let $\{\beta_n\}_{n=0}^{\infty}$ and $\{\gamma_n\}_{n=0}^{\infty}$ be monotonically increasing sequences of positive integers with $\beta_n\le\gamma_n$ for every $n$, such that
\[ \sum_{n=0}^{\infty}\frac{1}{\beta_n^{w_0}\beta_{n+1}^{w_1}\cdots\beta_{n+d-1}^{w_{d-1}}}<\infty,\qquad\lim_{n\to\infty}\frac{\beta_n}{\gamma_n}=0, \]
and
\[ \lim_{n\to\infty}\Bigl(\frac{\beta_n}{\gamma_{n+1}}\Bigr)^{w_0}\!\cdots\Bigl(\frac{\beta_{n+d-2}}{\gamma_{n+d-1}}\Bigr)^{w_{d-2}}\Bigl(\frac{\beta_{n+d-1}}{\beta_{n+d}}\Bigr)^{w_{d-1}}\beta_{n+d-1}=\infty. \]
Then there exists a sequence $\{a_n\}_{n=0}^{\infty}$ of positive integers with $a_n\in[\beta_n,\gamma_n]$ for every $n$ such that $S_{\mathbf{w}}(\{a_n\},\{1\}_{n})\in\mathbb{Q}$. -/)
  (proof := /-- Let $J_n\coloneq[\beta_n,\gamma_n]\cap\mathbb{N}$. We show that there exists $M\in\mathbb{N}$ such that for every $N\ge M$ and every choice $a_n\in J_n$, $0\le n\le N$, the interval
\[ \bigl[S_{\mathbf{w}}(a_1,\dots,a_N,\gamma_{N+1},\gamma_{N+2},\dots),\;S_{\mathbf{w}}(a_1,\dots,a_N,\beta_{N+1},\beta_{N+2},\dots)\bigr] \]
is the union, over $a_{N+1}\in J_{N+1}$, of the intervals obtained by replacing the first $\gamma_{N+1}$ above by $a_{N+1}$.

The only non-trivial verification is that for large $N$ and any $a_{N+1}\neq\gamma_{N+1}$ the upper endpoint corresponding to $a_{N+1}+1$ exceeds the lower endpoint corresponding to $a_{N+1}$, which reduces (after discarding higher-order terms that fit together automatically) to a two-term inequality equivalent to
\[ \Bigl(\frac{\beta_{N-d+2}}{\gamma_{N-d+3}}\Bigr)^{w_0}\!\cdots\Bigl(\frac{\beta_{N-1}}{\gamma_{N}}\Bigr)^{w_{d-2}}\Bigl(\frac{\beta_{N}}{\beta_{N+1}}\Bigr)^{w_{d-1}}\beta_{N}\ge K_{\mathbf{w}}, \]
for a constant $K_{\mathbf{w}}$ depending only on $\mathbf{w}$. By the third hypothesis, the left-hand side tends to $\infty$, so the inequality holds for all sufficiently large $N$.

By induction, an arbitrary $x$ in the outermost interval (with $N=M$) is realised as $S_{\mathbf{w}}(a_1,a_2,\dots)$ for some choice $a_n\in J_n$; and by summability the interval-lengths shrink to zero. Choosing $x$ to be a rational number inside this interval completes the proof. -/)
  (title := /-- Existence of rational value in a nested-interval construction -/)
  (latexEnv := "lemma")]
lemma negative (d : ℕ) (hd : 0 < d) (w : Fin d → ℕ)
    (hw : 1 ≤ w ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩)
    (β γ : ℕ → ℕ) (hβ_pos : ∀ n, 0 < β n) (hγ_pos : ∀ n, 0 < γ n)
    (hβ_mono : Monotone β) (hγ_mono : Monotone γ)
    (hβγ : ∀ n, β n ≤ γ n)
    (hβ_sum : Summable (fun n : ℕ =>
        (1 : ℝ) / ∏ j : Fin d, ((β (n + j) : ℝ) ^ (w j : ℕ))))
    (hβγ_ratio :
      Filter.Tendsto (fun n => (β n : ℝ) / (γ n : ℝ)) Filter.atTop (nhds 0))
    (hcond_limit :
      Filter.Tendsto
        (fun n : ℕ =>
          (∏ j : Fin d,
              (if (j : ℕ) + 1 < d then
                  ((β (n + j) : ℝ) / (γ (n + j + 1) : ℝ)) ^ (w j : ℕ)
                else
                  ((β (n + j) : ℝ) / (β (n + j + 1) : ℝ)) ^ (w j : ℕ)))
            * (β (n + d - 1) : ℝ))
        Filter.atTop Filter.atTop) :
    ∃ a : ℕ → ℕ, (∀ n, β n ≤ a n ∧ a n ≤ γ n) ∧
      ¬ Irrational (S_w d w a (fun _ => 1)) := by
  sorry

/-!
## §14. Theorem: construction of a rational instance at the $\tilde{c}_{\mathbf{w}}$-threshold
-/

@[blueprint "thm:erdos1051-construction"
  (statement := /-- Fix a positive integer $d$ and a tuple $\mathbf{w}=(w_0,\dots,w_{d-1})\in\mathbb{N}^d$ with $w_{d-1}\ge 1$, and let $\tilde{c}_{\mathbf{w}}$ be the largest positive real root of $\widetilde{P}_{\mathbf{w}}$ (\cref{def:c-w-tilde}). For every real $C>1$, there exists a strictly increasing sequence of positive integers $\{a_n\}_{n=0}^{\infty}$ such that
\[ \lim_{n\to\infty} a_n^{1/\tilde{c}_{\mathbf{w}}^{\,n}}=C\qquad\text{and}\qquad S_{\mathbf{w}}(\{a_n\},\{1\}_{n})\in\mathbb{Q}. \] -/)
  (proof := /-- Write $c\coloneq\tilde{c}_{\mathbf{w}}$. By \cref{lem:c-w-tilde-spec}, $c>1$ and $\widetilde{P}_{\mathbf{w}}(c)=0$; from \cref{def:p-w-tilde} this is exactly $(c-1)\sum_{j=0}^{d-1} w_j c^{\,j}=c^{d-1}$. Choose, for $n\in\mathbb{N}$,
\[ \beta_n\coloneq\lfloor C^{c^{n}+n^{2}+1}\rfloor\quad\text{and}\quad \gamma_n\coloneq\lfloor C^{c^{n}+n^{2}+n}\rfloor. \]
The summability and the limit $\lim \beta_n/\gamma_n=0$ are immediate from $c>1$ and $C>1$. The third hypothesis of \cref{lem:negative} reduces, after using the defining equation of $c$, to $\lim_{n}C^{n^{2}+O(n)}=\infty$, which holds.

Applying \cref{lem:negative} yields a sequence $\{a_n\}_{n}$ with $a_n\in[\beta_n,\gamma_n]$ and $S_{\mathbf{w}}(\{a_n\},\{1\}_{n})\in\mathbb{Q}$. Such a sequence satisfies $\lim a_n^{1/c^{n}}=C$. It is strictly increasing once $\gamma_n<\beta_{n+1}$, which holds for every sufficiently large $n$; redefining the first finite block as $a_n\coloneq n$ (which does not affect rationality) yields a strictly increasing sequence with the stated limit. -/)
  (title := /-- Construction of a rational sum at the $\tilde{c}_{\mathbf{w}}$-threshold -/)
  (latexEnv := "theorem")]
theorem erdos1051_construction (d : ℕ) (hd : 0 < d) (w : Fin d → ℕ)
    (hw : 1 ≤ w ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩)
    (C : ℝ) (hC : 1 < C) :
    ∃ a : ℕ → ℕ, (∀ n, 0 < a n) ∧ StrictMono a ∧
      Filter.Tendsto (fun n => (a n : ℝ) ^ ((1 : ℝ) / (c_w_tilde d w) ^ n))
          Filter.atTop (nhds C) ∧
      ¬ Irrational (S_w d w a (fun _ => 1)) := by
  sorry_using [c_w_tilde_spec, negative]

/-!
## §15. Theorem $\mathrm{T}_{\mathrm{sharp}}$, Part (2): sharpness of the $\psi$-threshold
-/

@[blueprint "thm:erdos1051-sharp-t2"
  (statement := /-- Fix a positive integer $d$, and let $\psi_d>1$ be the unique positive solution of $\psi^d=\psi^{d-1}+1$ (\cref{def:psi}). For every real number $C\in(1,\infty)$ there exists a strictly increasing sequence of positive integers $\{a_n\}_{n=0}^{\infty}$ satisfying
\[ \lim_{n\to\infty} a_n^{1/\psi_d^{\,n}}=C \]
and
\[ \sum_{n=1}^{\infty}\frac{1}{a_n\,a_{n+1}\,\cdots\,a_{n+d-1}}\in\mathbb{Q}. \] -/)
  (proof := /-- Take $\mathbf{w}=(1,1,\dots,1)\in\mathbb{N}^d$. Then $W=1$, so $P_{\mathbf{w}}=\widetilde{P}_{\mathbf{w}}$ and hence $\psi_d=c_{\mathbf{w}}=\tilde{c}_{\mathbf{w}}$ by \cref{def:psi}, \cref{def:c-w}, and \cref{def:c-w-tilde}. \cref{thm:erdos1051-construction} applied to this $\mathbf{w}$ produces the required sequence $\{a_n\}_{n=0}^{\infty}$ with $\lim a_n^{1/\psi_d^{n}}=C$ and $S_{\mathbf{w}}(\{a_n\},\{1\}_{n})\in\mathbb{Q}$, which is the claimed series. -/)
  (title := /-- Sharp $\psi$-threshold (negative side) -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_t2 (d : ℕ) (hd : 0 < d) (C : ℝ) (hC : 1 < C) :
    ∃ a : ℕ → ℕ, (∀ n, 0 < a n) ∧ StrictMono a ∧
      Filter.Tendsto (fun n => (a n : ℝ) ^ ((1 : ℝ) / (psi d) ^ n))
          Filter.atTop (nhds C) ∧
      ¬ Irrational (S_w d (fun _ : Fin d => (1 : ℕ)) a (fun _ => 1)) := by
  sorry_using [erdos1051_construction]

/-!
## §16. Theorem: the original Erdős–Graham Question 1051

Corollary of \cref{thm:erdos1051-sharp-t1} for $d=2$, where $\psi_2=\phi$ is the
golden ratio.
-/

@[blueprint "thm:erdos1051-que"
  (statement := /-- Let $\{a_n\}_{n=0}^{\infty}$ be a strictly increasing sequence of positive integers satisfying
\[ \liminf_{n\to\infty} a_n^{1/2^{\,n}}>1. \]
Then the real number $\sum_{n=0}^{\infty}1/(a_n a_{n+1})$ is irrational. This is the positive answer to Question 1051 of Erdős and Graham. -/)
  (proof := /-- Take $d=2$. Then $\psi_2=\phi=(1+\sqrt{5})/2<2$ is the golden ratio (\cref{def:psi}). Any strictly increasing sequence of positive integers is in particular monotonically increasing, and the hypothesis $\liminf a_n^{1/2^{n}}>1$ supplies constants $C>1$ and $N_0$ such that $a_n\ge C^{2^{n}}$ for every $n\ge N_0$; therefore $\log a_n\ge 2^{n}\log C$ and
\[ a_n^{1/\phi^{n}}\ge \exp\bigl((2/\phi)^{n}\log C\bigr)\;\to\;\infty,\qquad n\to\infty, \]
since $2/\phi>1$. Hence $\lim_{n\to\infty} a_n^{1/\psi_2^{n}}=\infty$, and \cref{thm:erdos1051-sharp-t1} gives the irrationality of the series $\sum 1/(a_n a_{n+1})=S_{(1,1)}(\{a_n\},\{1\}_{n})$. -/)
  (title := /-- Positive answer to Erdős–Graham Question 1051 -/)
  (latexEnv := "theorem")]
theorem erdos1051_que (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n)
    (ha_strictMono : StrictMono a)
    (hliminf : (1 : EReal) <
      Filter.liminf
          (fun n : ℕ => (((a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n) : ℝ) : EReal))
          Filter.atTop) :
    Irrational (S_w 2 (fun _ : Fin 2 => (1 : ℕ)) a (fun _ => 1)) := by
  sorry_using [erdos1051_sharp_t1]









