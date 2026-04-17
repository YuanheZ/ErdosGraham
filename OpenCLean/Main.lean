import Mathlib
import Architect

set_option linter.all false
set_option maxHeartbeats 0

/-!
# Blueprint: Irrationality of rapidly converging series (Erdős-Graham 1051)

This file formalises the theorems and supporting lemmas of Barreto-Kang-Kim-Kovač-Zhang
resolving a problem of Erdős and Graham on the irrationality of
$\sum_{n=1}^{\infty} 1/(a_n a_{n+1})$. The blueprint contains four target theorems
(answering the original question and three generalisations) together with the
supporting analytic machinery.

Indexing convention. Sequences $a : \mathbb{N} \to \mathbb{N}$ are $0$-indexed, so
that $a_0, a_1, a_2, \ldots$ corresponds to the paper's $a_1, a_2, a_3, \ldots$.
Growth conditions phrased "for all $n \ge 1$" in the paper become "for all $n \ge 0$
with $n$ replaced by $n+1$" in the formalisation.
-/

@[blueprint "def:weighted-product"
  (statement := /-- Fix a natural number $d \ge 0$, a weight tuple $w : \mathrm{Fin}\,d \to \mathbb{N}$, and a sequence $a : \mathbb{N} \to \mathbb{N}$. The \emph{weighted product at base $n$} is the real number
$$ \Pi_d(w,a,n) \;\coloneqq\; \prod_{j=0}^{d-1} a(n+j)^{w_j}, $$
with the convention that the empty product ($d = 0$) equals $1$. -/)
  (title := /-- Weighted Product $\prod_{j=0}^{d-1} a_{n+j}^{w_j}$ -/)
  (latexEnv := "definition")]
noncomputable def weighted_product (d : ℕ) (w : Fin d → ℕ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∏ j : Fin d, ((a (n + (j : ℕ)) : ℝ) ^ (w j))

@[blueprint "def:weighted-term"
  (statement := /-- Fix $d, w, a$ as in \cref{def:weighted-product}, and an auxiliary sequence $b : \mathbb{N} \to \mathbb{N}$. The \emph{weighted term at index $n$} is the real number
$$ t_d(w, a, b, n) \;\coloneqq\; \frac{b(n)}{\Pi_d(w, a, n)}. $$
If the denominator vanishes, the term is defined to be $0$ by the convention on real-valued division in Mathlib; this situation is excluded in all theorems below by the standing positivity hypothesis on $a$. -/)
  (title := /-- Weighted Term $b_n / \prod_{j} a_{n+j}^{w_j}$ -/)
  (latexEnv := "definition")]
noncomputable def weighted_term (d : ℕ) (w : Fin d → ℕ) (a b : ℕ → ℕ) (n : ℕ) : ℝ :=
  (b n : ℝ) / weighted_product d w a n

@[blueprint "def:weighted-sum"
  (statement := /-- For $d, w, a, b$ as in \cref{def:weighted-term}, the \emph{weighted sum} is the real number
$$ S_d(w, a, b) \;\coloneqq\; \sum_{n=0}^{\infty} t_d(w, a, b, n), $$
defined as the unconditional (Tsum) sum of the real sequence $\{t_d(w, a, b, n)\}_{n \ge 0}$. The sum is set to $0$ by convention whenever the series fails to be summable. -/)
  (title := /-- Weighted Sum $S_{\mathbf{w}}(\{a_n\},\{b_n\}) = \sum_{n} b_n / \prod_j a_{n+j}^{w_j}$ -/)
  (latexEnv := "definition")]
noncomputable def weighted_sum (d : ℕ) (w : Fin d → ℕ) (a b : ℕ → ℕ) : ℝ :=
  ∑' n, weighted_term d w a b n

@[blueprint "def:poly-P"
  (statement := /-- Fix a natural number $d \ge 1$ and a weight tuple $w : \mathrm{Fin}\, d \to \mathbb{N}$. Let $W := \max_{0 \le j < d} w_j$. The \emph{primary characteristic polynomial} is the real-valued function
$$ P_d(w, x) \;\coloneqq\; (x - 1) \sum_{j=0}^{d-1} w_j x^j \;-\; W\, x^{d-1}. $$
For $d = 0$ the definition gives the zero function; in what follows we always work under the hypothesis $d \ge 1$, so $W$ is interpreted via Mathlib's $\mathrm{Finset.univ.sup}$ with value $0$ in the degenerate case. -/)
  (title := /-- Primary Characteristic Polynomial $P_{\mathbf{w}}(x)$ -/)
  (latexEnv := "definition")]
noncomputable def poly_P (d : ℕ) (w : Fin d → ℕ) (x : ℝ) : ℝ :=
  (x - 1) * (∑ j : Fin d, (w j : ℝ) * x ^ (j : ℕ))
    - ((Finset.univ.sup w : ℕ) : ℝ) * x ^ (d - 1)

@[blueprint "def:poly-Pt"
  (statement := /-- Fix a natural number $d \ge 1$ and a weight tuple $w : \mathrm{Fin}\, d \to \mathbb{N}$. The \emph{secondary characteristic polynomial} is the real-valued function
$$ \widetilde{P}_d(w, x) \;\coloneqq\; (x - 1) \sum_{j=0}^{d-1} w_j x^j \;-\; x^{d-1}. $$
As with \cref{def:poly-P}, the formalisation extends the definition to $d = 0$ by the zero function, and we always work under $d \ge 1$. -/)
  (title := /-- Secondary Characteristic Polynomial $\widetilde{P}_{\mathbf{w}}(x)$ -/)
  (latexEnv := "definition")]
noncomputable def poly_Pt (d : ℕ) (w : Fin d → ℕ) (x : ℝ) : ℝ :=
  (x - 1) * (∑ j : Fin d, (w j : ℝ) * x ^ (j : ℕ)) - x ^ (d - 1)

@[blueprint "lem:mahler-criterion"
  (statement := /-- \emph{Mahler's irrationality criterion.} Let $\{z_n\}_{n \ge 0}$ be a sequence of non-negative rational numbers, and let $S \in \mathbb{R}$ be the sum of the real series $\sum_{n=0}^{\infty} z_n$, in the sense of $\mathrm{HasSum}$. Assume $z_n > 0$ for infinitely many $n \ge 0$. Suppose $\{D_N\}_{N \ge 0}$ is a sequence of positive natural numbers such that for every $N \ge 0$, the real number $D_N \sum_{n=0}^{N} z_n$ is an integer. If for every $\varepsilon > 0$ there are infinitely many $N \ge 0$ with
$$ D_N \Bigl( S - \sum_{n=0}^{N} z_n \Bigr) \;<\; \varepsilon, $$
then $S$ is irrational. -/)
  (proof := /-- We argue by contradiction. Assume $S \in \mathbb{Q}$ and write $S = p/q$ in lowest terms with $q \ge 1$.
  \\
  \emph{Step 1: Integrality.} By hypothesis $D_N \sum_{n=0}^{N} z_n \in \mathbb{Z}$, and $S = p/q$ implies $q D_N S = D_N p \in \mathbb{Z}$. Hence
$$ q D_N \Bigl( S - \sum_{n=0}^{N} z_n \Bigr) \;=\; D_N p \;-\; q D_N \sum_{n=0}^{N} z_n \;\in\; \mathbb{Z}. $$
  \emph{Step 2: Positivity.} Since $z_n \ge 0$ for every $n$ and $z_n > 0$ for infinitely many $n$, for every $N \ge 0$ there exists $m > N$ with $z_m > 0$; together with the convergence of $\sum_n z_n$ to $S$, this gives $S - \sum_{n=0}^{N} z_n > 0$ for every $N \ge 0$.
  \\
  \emph{Step 3: Lower bound.} Combining Steps 1 and 2, $q D_N (S - \sum_{n=0}^{N} z_n)$ is a positive integer, and therefore $D_N(S - \sum_{n=0}^{N} z_n) \ge 1/q$ for every $N \ge 0$.
  \\
  \emph{Step 4: Contradiction.} Apply the hypothesis with $\varepsilon \coloneqq 1/(2q) > 0$: there exists $N \ge 0$ with $D_N(S - \sum_{n=0}^N z_n) < 1/(2q)$, contradicting Step 3. -/)
  (title := /-- Mahler's Irrationality Criterion -/)
  (latexEnv := "lemma")]
lemma mahler_criterion (z : ℕ → ℚ) (S : ℝ) (D : ℕ → ℕ)
    (h_nonneg : ∀ n, 0 ≤ z n)
    (h_pos_freq : ∃ᶠ n in Filter.atTop, 0 < z n)
    (h_sum : HasSum (fun n => (z n : ℝ)) S)
    (h_D_pos : ∀ N, 0 < D N)
    (h_D_int : ∀ N, ∃ k : ℤ,
      (D N : ℝ) * (∑ n ∈ Finset.range (N + 1), (z n : ℝ)) = (k : ℝ))
    (h_tail : ∀ ε : ℝ, 0 < ε → ∃ᶠ N in Filter.atTop,
        (D N : ℝ) * (S - ∑ n ∈ Finset.range (N + 1), (z n : ℝ)) < ε) :
    Irrational S := by
  sorry

@[blueprint "lem:borel-peaks"
  (statement := /-- \emph{Borel's peak lemma.} Let $\{\delta_m\}_{m \ge 0}$ and $\{\mu_m\}_{m \ge 0}$ be sequences of positive real numbers with $\sum_{m=0}^{\infty} \delta_m < \infty$ and $\limsup_{m \to \infty} \mu_m = \infty$, the latter formulated as: for every real $M$ there are infinitely many $m \ge 0$ with $M \le \mu_m$. Then the set of \emph{peak indices}
$$ \mathcal{P} \;\coloneqq\; \bigl\{ m \in \mathbb{N} \,:\, \mu_{m+1} \,>\, (1 + \delta_m) \max_{0 \le k \le m} \mu_k \bigr\} $$
is infinite. -/)
  (proof := /-- Suppose, towards a contradiction, that $\mathcal{P}$ is finite. Let $m_0 \in \mathbb{N}$ be strictly greater than every element of $\mathcal{P}$. Then for every $m \ge m_0$ the failure $m \notin \mathcal{P}$ yields
$$ \mu_{m+1} \;\le\; (1 + \delta_m) \max_{0 \le k \le m} \mu_k. $$
An induction on $m \ge m_0$ then gives $\max_{0 \le k \le m+1} \mu_k \le (1 + \delta_m) \max_{0 \le k \le m} \mu_k$, and iterating,
$$ \max_{0 \le k \le m} \mu_k \;\le\; \max_{0 \le k \le m_0} \mu_k \cdot \prod_{\ell = m_0}^{m-1} (1 + \delta_\ell) \;\le\; \max_{0 \le k \le m_0} \mu_k \cdot \prod_{\ell = 0}^{\infty} (1 + \delta_\ell) $$
for every $m \ge m_0$. The convergence of $\sum_{\ell = 0}^{\infty} \delta_\ell$ (with positive summands) forces the infinite product $\prod_{\ell = 0}^{\infty} (1 + \delta_\ell)$ to be finite, for instance via the estimate $\prod (1 + \delta_\ell) \le \exp\bigl(\sum \delta_\ell\bigr) < \infty$. Hence $\{\mu_m\}_{m \ge 0}$ is bounded above. This contradicts the hypothesis that for every real $M$ there are infinitely many $m$ with $\mu_m \ge M$. -/)
  (title := /-- Borel's Peak Lemma (cf.~\cite{Erdos1975}) -/)
  (latexEnv := "lemma")]
lemma borel_peaks (δ μ : ℕ → ℝ)
    (hδ_pos : ∀ m, 0 < δ m) (hμ_pos : ∀ m, 0 < μ m)
    (hδ_sum : Summable δ)
    (hμ_unbd : ∀ M : ℝ, ∃ᶠ m in Filter.atTop, M ≤ μ m) :
    Set.Infinite {m : ℕ | ∀ k, k ≤ m → (1 + δ m) * μ k < μ (m + 1)} := by
  sorry

@[blueprint "lem:dyadic-poly-bound"
  (statement := /-- \emph{Dyadic block estimate: polynomial growth regime.} Fix real numbers $\eta, \tau$ with $0 \le \eta < \tau$. There exists a constant $C = C(\eta, \tau) > 0$ with the following property. Let $\{x_n\}_{n \ge 0}$ be a monotonically non-decreasing sequence of real numbers with $x_0 \ge e$, and let $\{y_n\}_{n \ge 0}$ be a sequence of real numbers such that $0 \le y_n \le (n+1)^{\eta}$ for every $n \ge 0$. Let $Q, R \in \mathbb{N}$ with $Q \le R$, and suppose further that $x_k \ge (k+1)^{1+\tau}$ for every integer $k$ with $Q \le k \le R$. Then
$$ \sum_{k=Q}^{R} \frac{y_k}{x_k} \;\le\; \frac{C}{x_Q^{(\tau - \eta)/(1 + \tau)}}. $$
-/)
  (proof := /-- Partition the index interval $[Q, R] \cap \mathbb{Z}$ into dyadic blocks
$$ I(j) \;\coloneqq\; \{ k \in \mathbb{Z} \,:\, Q \le k \le R,\; 2^{j} x_Q \le x_k \le 2^{j+1} x_Q \}, \qquad j \ge 0, $$
and bound the total sum via
$$ \sum_{k=Q}^{R} \frac{y_k}{x_k} \;\le\; \sum_{j=0}^{\infty} \sum_{k \in I(j)} \frac{y_k}{x_k} \;\le\; \sum_{j=0}^{\infty} \frac{\sum_{k \in I(j)} y_k}{2^{j} x_Q}. $$
For any $k \in I(j)$ the assumption $x_k \ge (k+1)^{1 + \tau}$ yields $k + 1 \le x_k^{1/(1+\tau)} \le (2^{j+1} x_Q)^{1/(1+\tau)}$, which bounds the cardinality $\# I(j) \le (2^{j+1} x_Q)^{1/(1+\tau)}$. Combined with the bound $y_k \le (k+1)^{\eta} \le (2^{j+1} x_Q)^{\eta/(1+\tau)}$ this gives
$$ \sum_{k \in I(j)} y_k \;\le\; (2^{j+1} x_Q)^{\eta/(1+\tau)} \cdot \#I(j) \;\le\; (2^{j+1} x_Q)^{(1+\eta)/(1+\tau)}. $$
Substituting back and summing the resulting geometric series (which converges because $\tau > \eta$ forces the ratio $2^{-(\tau-\eta)/(1+\tau)}$ to be strictly less than $1$),
$$ \sum_{k=Q}^{R} \frac{y_k}{x_k} \;\le\; \sum_{j=0}^{\infty} \frac{(2^{j+1} x_Q)^{(1+\eta)/(1+\tau)}}{2^{j} x_Q} \;=\; \frac{2^{(1+\eta)/(1+\tau)}}{x_Q^{(\tau-\eta)/(1+\tau)}} \sum_{j=0}^{\infty} \left( \frac{1}{2^{(\tau-\eta)/(1+\tau)}} \right)^{j}, $$
and choosing $C = C(\eta, \tau)$ to be the right-hand geometric factor completes the proof. The constant depends only on $\eta$ and $\tau$, and not on the particular sequences $\{x_n\}, \{y_n\}$, nor on $Q, R$. -/)
  (title := /-- Dyadic Block Estimate (Polynomial Regime, Lemma 3(i)) -/)
  (latexEnv := "lemma")]
lemma dyadic_poly_bound {η τ : ℝ} (hη : 0 ≤ η) (hτ : η < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℕ → ℝ) (Q R : ℕ),
      Q ≤ R → Real.exp 1 ≤ x 0 → Monotone x →
      (∀ k, 0 ≤ y k) → (∀ k, y k ≤ ((k + 1 : ℕ) : ℝ) ^ η) →
      (∀ k, Q ≤ k → k ≤ R → ((k + 1 : ℕ) : ℝ) ^ (1 + τ) ≤ x k) →
      ∑ k ∈ Finset.Icc Q R, y k / x k ≤ C / (x Q) ^ ((τ - η) / (1 + τ)) := by
  sorry

@[blueprint "lem:dyadic-exp-bound"
  (statement := /-- \emph{Dyadic block estimate: exponential growth regime.} Fix a real number $\eta \ge 0$. There exists a constant $C = C(\eta) > 0$ with the following property. Let $\{x_n\}_{n \ge 0}$ be a monotonically non-decreasing sequence of real numbers with $x_0 \ge e$, and let $\{y_n\}_{n \ge 0}$ be a sequence of real numbers such that $0 \le y_n \le (n+1)^{\eta}$ for every $n \ge 0$. Let $Q, R \in \mathbb{N}$ with $Q \le R$, and suppose $x_k \ge e^{k+1}$ for every integer $k$ with $Q \le k \le R$. Then
$$ \sum_{k=Q}^{R} \frac{y_k}{x_k} \;\le\; \frac{C \,(\log x_Q)^{1 + \eta}}{x_Q}. $$
-/)
  (proof := /-- Partition again into dyadic blocks
$$ I(j) \;\coloneqq\; \{ k \in \mathbb{Z} \,:\, Q \le k \le R,\; 2^{j} x_Q \le x_k \le 2^{j+1} x_Q \}, \qquad j \ge 0, $$
so that $\sum_{k=Q}^{R} y_k/x_k \le \sum_{j=0}^{\infty} (\sum_{k \in I(j)} y_k) / (2^{j} x_Q)$ as in \cref{lem:dyadic-poly-bound}. For $k \in I(j)$ we have $e^{k+1} \le x_k \le 2^{j+1} x_Q$, so $k + 1 \le \log(2^{j+1} x_Q) = (j+1)\log 2 + \log x_Q$; hence $k + 1 \ll j + \log x_Q$ with an implicit constant independent of $k, j, Q$. Since $y_k \le (k+1)^{\eta}$, this gives
$$ \sum_{k \in I(j)} y_k \;\le\; (k+1)^{\eta} \cdot \# I(j) \;\ll\; (j + \log x_Q)^{\eta} \cdot (j + \log x_Q) \;=\; (j + \log x_Q)^{1 + \eta}, $$
using $\#I(j) \le \max I(j) + 1 \ll j + \log x_Q$. Summing,
$$ \sum_{k=Q}^{R} \frac{y_k}{x_k} \;\ll\; \sum_{j=0}^{\infty} \frac{(j + \log x_Q)^{1+\eta}}{2^{j} x_Q}. $$
For $L \coloneqq \log x_Q \ge 1$ (valid because $x_Q \ge x_0 \ge e$) the elementary inequality $\sum_{j=0}^{\infty} (j + L)^{1+\eta}/2^j \le C'(\eta) \, L^{1 + \eta}$ yields the claim with $C = C(\eta)$ obtained by multiplying implicit constants. -/)
  (title := /-- Dyadic Block Estimate (Exponential Regime, Lemma 3(ii)) -/)
  (latexEnv := "lemma")]
lemma dyadic_exp_bound {η : ℝ} (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℕ → ℝ) (Q R : ℕ),
      Q ≤ R → Real.exp 1 ≤ x 0 → Monotone x →
      (∀ k, 0 ≤ y k) → (∀ k, y k ≤ ((k + 1 : ℕ) : ℝ) ^ η) →
      (∀ k, Q ≤ k → k ≤ R → Real.exp ((k + 1 : ℕ) : ℝ) ≤ x k) →
      ∑ k ∈ Finset.Icc Q R, y k / x k ≤ C * (Real.log (x Q)) ^ (1 + η) / (x Q) := by
  sorry

@[blueprint "lem:local-peak"
  (statement := /-- \emph{Local peak estimate.} Fix a positive integer $d$ and a weight tuple $w : \mathrm{Fin}\,d \to \mathbb{N}$ with $w_{d-1} \ge 1$. Let $W := \max_{0 \le j < d} w_j$, and let $c > 1$ be any real number with $P_d(w, c) = 0$, where $P_d$ is the polynomial of \cref{def:poly-P}. Let $a : \mathbb{N} \to \mathbb{N}$ be a sequence of positive integers, set $\mu_n \coloneqq (\log a_n)/c^{n+1}$ for every $n \ge 0$, and set $\delta_Q \coloneqq 1/(Q+1)^2$ for every $Q \ge 0$.
\\
Let $P, Q \in \mathbb{N}$ satisfy $P + d \le Q + 2$ (equivalently, $Q \ge P + d - 2$) and assume
$$ \mu_{Q+1} \;>\; (1 + \delta_Q) \max_{P \le k \le Q} \mu_k. $$
Then, denoting by $\Pi_d$ the weighted product of \cref{def:weighted-product},
$$ \frac{\prod_{k=P}^{Q} a_k^{\,W}}{\Pi_d(w, a, Q_0)} \;\le\; \Bigl( \frac{1}{a_{Q+1}} \Bigr)^{1/((Q+1)^2 + 1)}, $$
where $Q_0 \coloneqq Q - d + 2$, so that $\Pi_d(w, a, Q_0) = a_{Q_0}^{w_0} a_{Q_0+1}^{w_1} \cdots a_{Q_0+d-1}^{w_{d-1}} = a_{Q-d+2}^{w_0} \cdots a_{Q+1}^{w_{d-1}}$. -/)
  (proof := /-- The hypothesis $P_d(w, c) = 0$ reads $(c-1) \sum_{j=0}^{d-1} w_j c^j = W c^{d-1}$. Consequently, using the geometric series identity for $c > 1$,
$$ W \sum_{k=P}^{Q} c^k \;\le\; W \sum_{k=1}^{Q} c^k \;\le\; \frac{W c^{Q+1}}{c - 1} \;=\; c^{Q_0} \cdot \frac{W c^{d-1}}{c - 1} \;=\; c^{Q_0} \sum_{j=0}^{d-1} w_j c^{j}. \qquad (\star) $$
Taking logarithms of the ratio, applying the definitions $\log a_n = c^{n+1} \mu_n$ (after re-indexing to match $\Pi_d(w, a, Q_0)$) and splitting the two sums yields
$$ \log \frac{\prod_{k=P}^{Q} a_k^{W}}{\Pi_d(w, a, Q_0)} \;=\; W \sum_{k=P}^{Q} c^{k+1} \mu_k \;-\; \sum_{j=0}^{d-1} w_j c^{Q_0 + j + 1} \mu_{Q_0 + j}. $$
Decompose the right-hand side into (i) the contribution from indices $k < Q_0$, (ii) the contribution from $Q_0 \le k \le Q$ with the weight difference $W - w_{k - Q_0} \ge 0$, and (iii) the single negative contribution from the index $Q + 1$, which equals $-w_{d-1} c^{(Q+1) + 1} \mu_{Q+1}$.
\\
Using the peak hypothesis $\mu_{Q+1} > (1 + \delta_Q) \max_{P \le k \le Q} \mu_k$, we bound
$$ \mu_k \;\le\; \frac{\mu_{Q+1}}{1 + \delta_Q} \qquad \text{for every } P \le k \le Q. $$
Combining this with $(\star)$, the sum of contributions (i) and (ii) is at most
$$ \frac{\mu_{Q+1}}{1 + \delta_Q}\Bigl( W \sum_{k=P}^{Q} c^{k+1} - c^{Q_0 + 1} \sum_{j=0}^{d-2} w_j c^j \Bigr) \;\le\; \frac{\mu_{Q+1}}{1 + \delta_Q}\, w_{d-1}\, c^{Q + 2}. $$
Adding the negative contribution $-w_{d-1} c^{Q+2} \mu_{Q+1}$ gives
$$ \log \frac{\prod_{k=P}^{Q} a_k^{W}}{\Pi_d(w, a, Q_0)} \;\le\; -\frac{\delta_Q \, \mu_{Q+1}}{1 + \delta_Q}\, w_{d-1}\, c^{Q+2} \;\le\; -\frac{c^{Q+2} \mu_{Q+1}}{(Q+1)^2 + 1}, $$
because $w_{d-1} \ge 1$ and $\delta_Q / (1 + \delta_Q) \ge 1/((Q+1)^2 + 1)$. Exponentiating and using $c^{Q+2} \mu_{Q+1} = \log a_{Q+1}$ gives the stated estimate. -/)
  (title := /-- Local Peak Estimate (Lemma 6) -/)
  (latexEnv := "lemma")]
lemma local_peak (d : ℕ) (hd : 0 < d) (w : Fin d → ℕ)
    (hw_last : 1 ≤ w ⟨d - 1, by omega⟩)
    (c : ℝ) (hc : 1 < c) (hc_root : poly_P d w c = 0)
    (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n)
    (P Q : ℕ) (hPQ : P + d ≤ Q + 2)
    (hpeak : ∀ k, P ≤ k → k ≤ Q →
      (1 + 1 / (((Q : ℝ) + 1) ^ 2)) * (Real.log (a k) / c ^ (k + 1)) <
      Real.log (a (Q + 1)) / c ^ (Q + 2)) :
    (∏ k ∈ Finset.Icc P Q, (a k : ℝ)) ^ (Finset.univ.sup w : ℕ) /
        weighted_product d w a (Q - d + 2) ≤
      ((a (Q + 1) : ℝ)) ^ (- (1 / (((Q : ℝ) + 1) ^ 2 + 1))) := by
  sorry

@[blueprint "lem:prop-erdos1051-case-a"
  (statement := /-- \emph{Case (A) of Proposition \cref{lem:prop-erdos1051}.} Fix a positive integer $d$, a weight tuple $w : \mathrm{Fin}\,d \to \mathbb{N}$ with $w_{d-1} \ge 1$, a real $c > 1$ with $P_d(w, c) = 0$ (see \cref{def:poly-P}), sequences $a, b : \mathbb{N} \to \mathbb{N}$ of positive integers with $a$ monotonically non-decreasing, and real numbers $\eta, \tau$ with $0 < \eta < \tau$. Assume the growth bounds
$$ (b_n : \mathbb{R}) \le (n+1)^{\eta}, \qquad \Pi_d(w, a, n) \ge (n+1)^{1 + \tau} \qquad \text{for every } n \ge 0, $$
and the unboundedness $\limsup_{n \to \infty} a_n^{1/c^n} = \infty$. Let $W := \max_j w_j$ and let
$$ D_N \coloneqq \prod_{k=0}^{N} a_k^{\,W}, \qquad r_N \coloneqq \sum_{n = N + 1}^{\infty} \frac{b_n}{\Pi_d(w, a, n)}. $$
Assume in addition that there exists a positive integer $M \ge 2/\alpha$, where $\alpha \coloneqq (\tau - \eta)/(1 + \tau) > 0$, such that for infinitely many $N \ge 0$ one has $D_N^{M} \le \Pi_d(w, a, N + 1)$. Then for every $\varepsilon > 0$ there are infinitely many $N \ge 0$ with $D_N \, r_N < \varepsilon$. -/)
  (proof := /-- By \cref{lem:dyadic-poly-bound} applied with the shifted sequences $x_n \coloneqq \Pi_d(w, a, n+1)$ and $y_n \coloneqq (b_{n+1} : \mathbb{R})$, and with $Q = N$, $R \to \infty$, we obtain $r_N \ll 1/\Pi_d(w, a, N+1)^{\alpha}$ with an implicit constant depending only on $\eta, \tau$.
  \\
For any $N$ satisfying $D_N^M \le \Pi_d(w, a, N+1)$ this yields
$$ D_N \, r_N \;\ll\; \frac{D_N}{\Pi_d(w, a, N+1)^{\alpha}} \;\le\; \frac{\Pi_d(w, a, N+1)^{1/M}}{\Pi_d(w, a, N+1)^{\alpha}} \;=\; \Pi_d(w, a, N+1)^{\,1/M - \alpha}. $$
Because $M \ge 2/\alpha$ we have $1/M - \alpha \le -\alpha/2 < 0$, and the assumption on $a$ (together with $W, w_{d-1} \ge 1$) gives $\Pi_d(w, a, N+1) \to \infty$ as $N \to \infty$. Hence the right-hand side tends to $0$ along the subsequence of indices satisfying the Case (A) condition; in particular, for every $\varepsilon > 0$ there are infinitely many such $N$ with $D_N \, r_N < \varepsilon$. -/)
  (title := /-- Proposition \cref{lem:prop-erdos1051}: Case (A) -/)
  (latexEnv := "lemma")]
lemma prop_erdos1051_case_a (d : ℕ) (hd : 0 < d) (w : Fin d → ℕ)
    (hw_last : 1 ≤ w ⟨d - 1, by omega⟩)
    (c : ℝ) (hc : 1 < c) (hc_root : poly_P d w c = 0)
    (a b : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
    (ha_mono : Monotone a)
    (η τ : ℝ) (hη : 0 < η) (hητ : η < τ)
    (hb_bd : ∀ n, (b n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ η)
    (ha_bd : ∀ n, ((n + 1 : ℕ) : ℝ) ^ (1 + τ) ≤ weighted_product d w a n)
    (hlimsup : ∀ M : ℝ, ∃ᶠ n in Filter.atTop, M ≤ (a n : ℝ) ^ ((1 : ℝ) / c ^ n))
    (M : ℕ) (hM : (2 : ℝ) / ((τ - η) / (1 + τ)) ≤ (M : ℝ))
    (h_caseA : ∃ᶠ N in Filter.atTop,
      ((∏ k ∈ Finset.range (N + 1), (a k : ℝ)) ^ (Finset.univ.sup w : ℕ)) ^ M ≤
        weighted_product d w a (N + 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ N in Filter.atTop,
      (∏ k ∈ Finset.range (N + 1), (a k : ℝ)) ^ (Finset.univ.sup w : ℕ) *
        (weighted_sum d w a b - ∑ n ∈ Finset.range (N + 1), weighted_term d w a b n) < ε := by
  sorry_using [dyadic_poly_bound]

@[blueprint "lem:prop-erdos1051-case-b"
  (statement := /-- \emph{Case (B) of Proposition \cref{lem:prop-erdos1051}.} Under the standing hypotheses of \cref{lem:prop-erdos1051-case-a} (the same $d, w, c, a, b, \eta, \tau$, the same growth and $\limsup$ assumptions, and with $D_N, r_N$ as defined there), assume instead that
$$ a_n \;\ge\; e^{n+1} \qquad \text{for every } n \ge 0. $$
Then for every $\varepsilon > 0$ there are infinitely many $N \ge 0$ with $D_N \, r_N < \varepsilon$. -/)
  (proof := /-- Because $w_{d-1} \ge 1$ and the $a_k$ are monotonically non-decreasing positive integers, for every $n \ge 0$ we have $\Pi_d(w, a, n) \ge a_{n+d-1}^{\,w_{d-1}} \ge a_n \ge e^{n+1}$. Hence by \cref{lem:dyadic-exp-bound} applied with $x_n \coloneqq \Pi_d(w, a, n+1)$, $y_n \coloneqq (b_{n+1} : \mathbb{R})$, $Q = N$, $R \to \infty$, we obtain the tail bound
$$ r_N \;\ll\; \frac{(\log \Pi_d(w, a, N+1))^{1 + \eta}}{\Pi_d(w, a, N+1)}. $$
\cref{lem:borel-peaks} with $\delta_m = 1/(m+1)^2$ and $\mu_m = \log a_m / c^{m+1}$ (which satisfy $\sum_m \delta_m < \infty$ and $\limsup \mu_m = \infty$ by the hypothesis $\limsup a_n^{1/c^n} = \infty$) supplies an infinite peak-index set $\mathcal{P}$, and along $N \in \mathcal{P}$ the local peak estimate \cref{lem:local-peak} with $P = 0$, $Q = N$ gives
$$ \frac{D_N}{\Pi_d(w, a, N+1)} \;=\; \frac{(\prod_{k=0}^{N} a_k)^{W}}{\Pi_d(w, a, N+1)} \;\le\; a_{N+1}^{-1/((N+1)^2 + 1)}. $$
Combining the two displays,
$$ \log(D_N\, r_N) \;\le\; -\frac{\log a_{N+1}}{(N+1)^2 + 1} \;+\; (1 + \eta) \log \log \Pi_d(w, a, N+1) \;+\; O(1). $$
Since $\Pi_d(w, a, N+1) \le a_{N+1}^{\sum_j w_j}$ and $\log a_{N+1} = c^{N+2} \mu_{N+1}$, we have $\log \log \Pi_d(w, a, N+1) \le \log \log a_{N+1} + O(1) \ll N + \log \mu_{N+1}$. Therefore
$$ \log(D_N\, r_N) \;\le\; -\frac{c^{N+2} \mu_{N+1}}{(N+1)^2 + 1} \;+\; O(N) \;+\; O(\log \mu_{N+1}), $$
which tends to $-\infty$ as $N \to \infty$ along $\mathcal{P}$ because $c > 1$, $\mu_{N+1} \to \infty$ along $\mathcal{P}$, and $c^{N}/(N+1)^2$ dominates all polynomial and logarithmic terms. Hence $D_N \, r_N \to 0$ along $\mathcal{P}$, and in particular for every $\varepsilon > 0$ there are infinitely many $N \in \mathcal{P}$ with $D_N \, r_N < \varepsilon$. -/)
  (title := /-- Proposition \cref{lem:prop-erdos1051}: Case (B) -/)
  (latexEnv := "lemma")]
lemma prop_erdos1051_case_b (d : ℕ) (hd : 0 < d) (w : Fin d → ℕ)
    (hw_last : 1 ≤ w ⟨d - 1, by omega⟩)
    (c : ℝ) (hc : 1 < c) (hc_root : poly_P d w c = 0)
    (a b : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
    (ha_mono : Monotone a)
    (η τ : ℝ) (hη : 0 < η) (hητ : η < τ)
    (hb_bd : ∀ n, (b n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ η)
    (ha_bd : ∀ n, ((n + 1 : ℕ) : ℝ) ^ (1 + τ) ≤ weighted_product d w a n)
    (hlimsup : ∀ M : ℝ, ∃ᶠ n in Filter.atTop, M ≤ (a n : ℝ) ^ ((1 : ℝ) / c ^ n))
    (h_caseB : ∀ n : ℕ, Real.exp ((n + 1 : ℕ) : ℝ) ≤ (a n : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ N in Filter.atTop,
      (∏ k ∈ Finset.range (N + 1), (a k : ℝ)) ^ (Finset.univ.sup w : ℕ) *
        (weighted_sum d w a b - ∑ n ∈ Finset.range (N + 1), weighted_term d w a b n) < ε := by
  sorry_using [dyadic_exp_bound, local_peak, borel_peaks]

@[blueprint "lem:prop-erdos1051-case-c"
  (statement := /-- \emph{Case (C) of Proposition \cref{lem:prop-erdos1051}.} Under the standing hypotheses of \cref{lem:prop-erdos1051-case-a}, assume that neither Case (A) nor Case (B) holds. Specifically: there exists $N_0 \ge 0$ such that for every $N \ge N_0$,
$$ \Pi_d(w, a, N + 1) \;<\; D_N^{M}, $$
and there exist infinitely many $n \ge 0$ with $a_n < e^{n+1}$. Here $M \ge 2/\alpha$ is as in \cref{lem:prop-erdos1051-case-a}. Then for every $\varepsilon > 0$ there are infinitely many indices $Q \ge 0$ with $D_Q \, r_Q < \varepsilon$. -/)
  (proof := /-- We adapt Erd\H{o}s's strategy \cite{Erdos1975}. Using the failure-of-Case-A hypothesis and $a_{n+1} \le \Pi_d(w, a, n+1)$, a direct induction shows that for every $N \ge N_0$ and $k \ge 0$,
$$ D_{N + k} \;\le\; D_N^{\, A^{k}}, \qquad A \coloneqq \max\Bigl\{ MW + 1,\; \prod_{n=0}^{\infty} (1 + 1/(n+1)^2),\; W \sup_{x \ge 1} x^2/c^x \Bigr\}. $$
For any $R \in \mathcal{P}$ (the peak-index set from \cref{lem:borel-peaks} applied with $\mu_m = \log a_m / c^{m+1}$ and $\delta_m = 1/(m+1)^2$) that is large enough, let $P = P(R) < R$ be the largest index with $a_P < e^{P+1}$. Then $a_n \ge e^{n+1}$ for $P < n \le R+1$, $D_P \le e^{(P+1)^2 W}$, and combining with the iteration above gives
$$ \mu_{P + k} \;\le\; A^{k+1} \qquad \text{for every } k \ge 1. $$
Consequently $\mu_{R+1} \le A^{R - P + 2}$, and since $\mu_{R+1} \to \infty$ along $\mathcal{P}$, we must have $R - P \to \infty$.
\\
Next define
$$ \mathcal{P}^{\star} \;\coloneqq\; \{ m \in [P + d, R] \,:\, \mu_{m+1} > 1 \text{ and } \mu_{m+1} > (1 + \delta_m) \max_{P \le k \le m} \mu_k \}, $$
which contains $R$ (since $R \in \mathcal{P}$), and let $Q = Q(R)$ be its smallest element. Induction on $P + d + \ell$ for $1 \le \ell \le Q - P - d$ shows $\mu_{P + d + \ell} \le A^{d+2}$, hence
$$ \max_{P \le k \le Q} \mu_k \;\le\; A^{d+2}, \qquad \mu_{Q+1} > (1 + \delta_Q) \max_{P \le k \le Q} \mu_k, \qquad \mu_{Q+1} > 1. $$
\\
Split the tail as
$$ D_Q \, r_Q \;=\; \underbrace{D_Q \sum_{n=Q+1}^{R} \frac{b_n}{\Pi_d(w, a, n)}}_{=\Sigma_1(R)} \;+\; \underbrace{D_Q \sum_{n=R+1}^{\infty} \frac{b_n}{\Pi_d(w, a, n)}}_{=\Sigma_2(R)}. $$
\emph{Estimate for $\Sigma_1(R)$.} On $[P+1, R+1]$ we have $a_n \ge e^{n+1}$, so $\Pi_d(w, a, n) \ge a_n \ge e^{n+1}$. \cref{lem:dyadic-exp-bound} with $x_n = \Pi_d(w, a, n+1)$, $y_n = b_{n+1}$, $Q = Q$, $R = R$ yields $\sum_{n=Q+1}^{R} b_n/\Pi_d(w, a, n) \ll (\log \Pi_d(w, a, Q+1))^{1+\eta}/\Pi_d(w, a, Q+1)$. Combining with \cref{lem:local-peak} (applicable thanks to the $\max$-bound above) and the inequality $\log D_P \le (P+1)^2 W$ gives $\log\Sigma_1(R) \le -c^{Q+2}/((Q+1)^2 + 1) + O((Q+1)^2) \to -\infty$ as $R \to \infty$ along $\mathcal{P}$.
\\
\emph{Estimate for $\Sigma_2(R)$.} Only the polynomial bound $\Pi_d(w, a, n) \ge (n+1)^{1+\tau}$ is available. \cref{lem:dyadic-poly-bound} with the same setup gives $\sum_{n=R+1}^{\infty} b_n/\Pi_d(w, a, n) \ll 1/\Pi_d(w, a, R+1)^{\alpha}$. Since $\log D_Q \le W \cdot A^{d+2} \sum_{k=P+1}^{Q} c^{k+1} + \log D_P = O(c^{R+1})$ and $\log \Pi_d(w, a, R+1) \ge \log a_{R+1} = c^{R+2} \mu_{R+1}$, we conclude $\log \Sigma_2(R) \le c^{R+2}(-\alpha \mu_{R+1} + O(1)) \to -\infty$ as $R \to \infty$ along $\mathcal{P}$.
\\
Summing the two estimates, $D_{Q(R)} \, r_{Q(R)} \to 0$ along $R \in \mathcal{P}$. Since also $Q(R) \to \infty$ along $\mathcal{P}$, for every $\varepsilon > 0$ there are infinitely many $Q$ with $D_Q \, r_Q < \varepsilon$. -/)
  (title := /-- Proposition \cref{lem:prop-erdos1051}: Case (C) -/)
  (latexEnv := "lemma")]
lemma prop_erdos1051_case_c (d : ℕ) (hd : 0 < d) (w : Fin d → ℕ)
    (hw_last : 1 ≤ w ⟨d - 1, by omega⟩)
    (c : ℝ) (hc : 1 < c) (hc_root : poly_P d w c = 0)
    (a b : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
    (ha_mono : Monotone a)
    (η τ : ℝ) (hη : 0 < η) (hητ : η < τ)
    (hb_bd : ∀ n, (b n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ η)
    (ha_bd : ∀ n, ((n + 1 : ℕ) : ℝ) ^ (1 + τ) ≤ weighted_product d w a n)
    (hlimsup : ∀ M : ℝ, ∃ᶠ n in Filter.atTop, M ≤ (a n : ℝ) ^ ((1 : ℝ) / c ^ n))
    (M : ℕ) (hM : (2 : ℝ) / ((τ - η) / (1 + τ)) ≤ (M : ℝ))
    (h_caseC_noA : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      weighted_product d w a (N + 1) <
        ((∏ k ∈ Finset.range (N + 1), (a k : ℝ)) ^ (Finset.univ.sup w : ℕ)) ^ M)
    (h_caseC_noB : ∃ᶠ n in Filter.atTop, (a n : ℝ) < Real.exp ((n + 1 : ℕ) : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ N in Filter.atTop,
      (∏ k ∈ Finset.range (N + 1), (a k : ℝ)) ^ (Finset.univ.sup w : ℕ) *
        (weighted_sum d w a b - ∑ n ∈ Finset.range (N + 1), weighted_term d w a b n) < ε := by
  sorry_using [dyadic_poly_bound, dyadic_exp_bound, local_peak, borel_peaks]

@[blueprint "lem:prop-erdos1051"
  (statement := /-- \emph{Proposition (analytic core of \cref{thm:erdos1051-gen}).} Fix a positive integer $d$, a weight tuple $w : \mathrm{Fin}\, d \to \mathbb{N}$ with $w_{d-1} \ge 1$, a real $c > 1$ with $P_d(w, c) = 0$ (see \cref{def:poly-P}), sequences $a, b : \mathbb{N} \to \mathbb{N}$ of positive integers with $a$ monotonically non-decreasing, and real numbers $\eta, \tau$ with $0 < \eta < \tau$ satisfying
$$ (b_n : \mathbb{R}) \le (n+1)^{\eta}, \qquad \Pi_d(w, a, n) \ge (n+1)^{1+\tau} \qquad \text{for every } n \ge 0, $$
and $\limsup_{n \to \infty} a_n^{1/c^n} = \infty$. Let $W := \max_j w_j$ and
$$ D_N \coloneqq \prod_{k=0}^{N} a_k^{W}, \qquad r_N \coloneqq \sum_{n=N+1}^{\infty} \frac{b_n}{\Pi_d(w, a, n)}. $$
Then
$$ \liminf_{N \to \infty} D_N \, r_N \;=\; 0, $$
in the sense that for every $\varepsilon > 0$ there are infinitely many $N \ge 0$ with $D_N \, r_N < \varepsilon$. -/)
  (proof := /-- Let $M \coloneqq \lceil 2/\alpha \rceil$ with $\alpha \coloneqq (\tau-\eta)/(1+\tau) > 0$, and consider the dichotomies
\begin{enumerate}
\item[(A)] there are infinitely many $N$ with $D_N^{M} \le \Pi_d(w, a, N+1)$;
\item[(B)] $a_n \ge e^{n+1}$ for every $n \ge 0$.
\end{enumerate}
If (A) holds, the conclusion follows from \cref{lem:prop-erdos1051-case-a}. If (A) fails and (B) holds, the conclusion follows from \cref{lem:prop-erdos1051-case-b}. If both (A) and (B) fail, \cref{lem:prop-erdos1051-case-c} delivers the conclusion. -/)
  (title := /-- Proposition~\ref{prop:erdos1051}: $\liminf D_N r_N = 0$ -/)
  (latexEnv := "lemma")]
lemma prop_erdos1051 (d : ℕ) (hd : 0 < d) (w : Fin d → ℕ)
    (hw_last : 1 ≤ w ⟨d - 1, by omega⟩)
    (c : ℝ) (hc : 1 < c) (hc_root : poly_P d w c = 0)
    (a b : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
    (ha_mono : Monotone a)
    (η τ : ℝ) (hη : 0 < η) (hητ : η < τ)
    (hb_bd : ∀ n, (b n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ η)
    (ha_bd : ∀ n, ((n + 1 : ℕ) : ℝ) ^ (1 + τ) ≤ weighted_product d w a n)
    (hlimsup : ∀ M : ℝ, ∃ᶠ n in Filter.atTop, M ≤ (a n : ℝ) ^ ((1 : ℝ) / c ^ n)) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ N in Filter.atTop,
      (∏ k ∈ Finset.range (N + 1), (a k : ℝ)) ^ (Finset.univ.sup w : ℕ) *
        (weighted_sum d w a b - ∑ n ∈ Finset.range (N + 1), weighted_term d w a b n) < ε := by
  sorry_using [prop_erdos1051_case_a, prop_erdos1051_case_b, prop_erdos1051_case_c]

@[blueprint "thm:erdos1051-gen"
  (statement := /-- \emph{Main theorem (generalised irrationality).} Fix a positive integer $d$ and a weight tuple $w : \mathrm{Fin}\, d \to \mathbb{N}$ with $w_{d-1} \ge 1$. Let $c > 1$ be any real number such that $P_d(w, c) = 0$, where $P_d$ is the polynomial of \cref{def:poly-P}. Let $a, b : \mathbb{N} \to \mathbb{N}$ be sequences of positive integers, with $a$ monotonically non-decreasing, and let $0 < \eta < \tau$ be real numbers such that
$$ (b_n : \mathbb{R}) \le (n+1)^{\eta}, \qquad \Pi_d(w, a, n) \ge (n+1)^{1 + \tau} \qquad \text{for every } n \ge 0. $$
Assume further that
$$ \limsup_{n \to \infty} a_n^{1/c^{n}} \;=\; \infty $$
in the sense that for every real $M$ there are infinitely many $n \ge 0$ with $(a_n)^{1/c^n} \ge M$. Then the real number
$$ S_d(w, a, b) \;=\; \sum_{n=0}^{\infty} \frac{b_n}{\Pi_d(w, a, n)} $$
is irrational. -/)
  (proof := /-- Set $z_n \coloneqq (b_n : \mathbb{R})/\Pi_d(w, a, n)$, so $z_n \in \mathbb{Q}_{\ge 0}$ (since $a_k, b_k$ are positive integers and $W$-th powers remain positive integers) and $z_n > 0$ for every $n$ (in particular infinitely many $n$). With $D_N \coloneqq \prod_{k=0}^{N} a_k^{W}$, each of $\Pi_d(w, a, 0), \ldots, \Pi_d(w, a, N)$ divides $D_N$ because $W \ge w_j$ for every $j$; hence $D_N \sum_{n=0}^{N} z_n \in \mathbb{Z}$ for every $N \ge 0$.
  \\
\cref{lem:prop-erdos1051} provides the tail bound: for every $\varepsilon > 0$ there are infinitely many $N \ge 0$ with $D_N (S_d(w, a, b) - \sum_{n=0}^{N} z_n) < \varepsilon$. Apply \cref{lem:mahler-criterion} to the sequence $\{z_n\}$, the sum $S = S_d(w, a, b)$, and the denominator sequence $\{D_N\}$ to conclude that $S_d(w, a, b)$ is irrational. -/)
  (title := /-- Generalised Irrationality Theorem (Theorem 4) -/)
  (latexEnv := "theorem")]
theorem erdos1051_gen (d : ℕ) (hd : 0 < d) (w : Fin d → ℕ)
    (hw_last : 1 ≤ w ⟨d - 1, by omega⟩)
    (c : ℝ) (hc : 1 < c) (hc_root : poly_P d w c = 0)
    (a b : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
    (ha_mono : Monotone a)
    (η τ : ℝ) (hη : 0 < η) (hητ : η < τ)
    (hb_bd : ∀ n, (b n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ η)
    (ha_bd : ∀ n, ((n + 1 : ℕ) : ℝ) ^ (1 + τ) ≤ weighted_product d w a n)
    (hlimsup : ∀ M : ℝ, ∃ᶠ n in Filter.atTop, M ≤ (a n : ℝ) ^ ((1 : ℝ) / c ^ n)) :
    Irrational (weighted_sum d w a b) := by
  sorry_using [prop_erdos1051, mahler_criterion]

@[blueprint "lem:sharp-T1-reduction"
  (statement := /-- \emph{Reduction lemma for Theorem 3, Part (1).} Fix an integer $d \ge 1$ and a real number $\psi > 1$ with $\psi^d = \psi^{d-1} + 1$. Let $a : \mathbb{N} \to \mathbb{N}$ be a monotonically non-decreasing sequence of positive integers with
$$ \lim_{n \to \infty} a_n^{1/\psi^{n}} \;=\; \infty. $$
Then there exist a monotonically non-decreasing sequence $a' : \mathbb{N} \to \mathbb{N}$ of positive integers, a real number $\tau > 0$, and a natural number $N_0 \ge 0$ with the following properties:
\begin{enumerate}
\item[(i)] $a_n = a'_n$ for every $n \ge N_0$;
\item[(ii)] for every $n \ge 0$, $a'_n a'_{n+1} \cdots a'_{n+d-1} \ge (n+1)^{1 + \tau}$;
\item[(iii)] $\lim_{n \to \infty} (a'_n)^{1/\psi^{n}} = \infty$;
\item[(iv)] the difference $\sum_{n=0}^{\infty} 1/(a_n a_{n+1} \cdots a_{n+d-1}) - \sum_{n=0}^{\infty} 1/(a'_n a'_{n+1} \cdots a'_{n+d-1})$ is a rational number.
\end{enumerate}
  -/)
  (proof := /-- Since $\lim_{n \to \infty} a_n^{1/\psi^n} = \infty$ and $\psi > 1$, the elementary growth inequality $\psi^n > n$ for all sufficiently large $n$ implies $\log a_n \ge \psi^n \ge n+1$ for all sufficiently large $n$. In particular, for every $\tau > 0$ there exists $N_0 = N_0(\tau, d) \ge 0$ such that $a_n a_{n+1} \cdots a_{n+d-1} \ge (n+1)^{1+\tau}$ for every $n \ge N_0$.
  \\
  Fix $\tau \coloneqq 1$ and the associated $N_0$. Define the auxiliary sequence $a' : \mathbb{N} \to \mathbb{N}$ by $a'_n \coloneqq a_n$ for $n \ge N_0$, and $a'_n \coloneqq \max\bigl(a_{N_0}, (n+1)^{1 + \tau} + 1\bigr)$ for $0 \le n < N_0$. Then $a'$ is a non-decreasing sequence of positive integers by construction, and satisfies (i), (iii) trivially and (ii) for $n \ge N_0$. For $n < N_0$ property (ii) holds because every factor $a'_{n+j}$ is at least $(n+j+1)^{1+\tau} \ge (n+1)^{(1+\tau)/d}$ and there are $d$ factors.
  \\
  Finally, since $a$ and $a'$ agree for $n \ge N_0$, the term-by-term difference of the corresponding series is supported on finitely many indices $n < N_0$ and every term is rational; therefore the difference in (iv) is a finite sum of rationals, hence rational.
  \\
  \textbf{Honesty disclaimer.} The paper merely asserts that Theorem~3 Part~(1) is a ``special case of Theorem~4''; it neither states nor proves the above reduction. In particular, for monotonically non-decreasing (rather than strictly increasing) sequences the paper's later Remark~3(3) derivation does not apply, and the present lemma supplies the implicit bridging step. -/)
  (title := /-- Reduction Lemma: Modify Finitely Many Initial Terms of $\{a_n\}$ -/)
  (latexEnv := "lemma")]
lemma sharp_T1_reduction (d : ℕ) (hd : 0 < d)
    (ψ : ℝ) (hψ : 1 < ψ) (hψ_root : ψ ^ d = ψ ^ (d - 1) + 1)
    (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n) (ha_mono : Monotone a)
    (hlim : Filter.Tendsto (fun n => (a n : ℝ) ^ ((1 : ℝ) / ψ ^ n)) Filter.atTop Filter.atTop) :
    ∃ (a' : ℕ → ℕ) (τ : ℝ) (N₀ : ℕ),
      (∀ n, 0 < a' n) ∧ Monotone a' ∧ 0 < τ ∧
      (∀ n, N₀ ≤ n → a n = a' n) ∧
      (∀ n, ((n + 1 : ℕ) : ℝ) ^ (1 + τ) ≤
        ∏ j : Fin d, ((a' (n + (j : ℕ)) : ℝ))) ∧
      Filter.Tendsto (fun n => (a' n : ℝ) ^ ((1 : ℝ) / ψ ^ n)) Filter.atTop Filter.atTop ∧
      (∃ q : ℚ, (∑' n : ℕ, (1 : ℝ) / ∏ j : Fin d, (a (n + (j : ℕ)) : ℝ)) -
          (∑' n : ℕ, (1 : ℝ) / ∏ j : Fin d, (a' (n + (j : ℕ)) : ℝ)) = (q : ℝ)) := by
  sorry

@[blueprint "thm:erdos1051-sharp-T1"
  (statement := /-- \emph{Sharp theorem, Part (1).} Fix a positive integer $d$ and let $\psi > 1$ be a real number with $\psi^d = \psi^{d-1} + 1$. If $a : \mathbb{N} \to \mathbb{N}$ is a monotonically non-decreasing sequence of positive integers with
$$ \lim_{n \to \infty} a_n^{1/\psi^{n}} \;=\; \infty, $$
then the real number
$$ \sum_{n=0}^{\infty} \frac{1}{a_n a_{n+1} \cdots a_{n+d-1}} $$
is irrational. -/)
  (proof := /-- \cref{lem:sharp-T1-reduction} supplies a monotonically non-decreasing sequence $a'$, a real $\tau > 0$, and $N_0 \ge 0$ such that (i) $a, a'$ agree for $n \ge N_0$, (ii) $a'_n a'_{n+1} \cdots a'_{n+d-1} \ge (n+1)^{1+\tau}$ for every $n \ge 0$, (iii) $\lim_{n \to \infty} (a'_n)^{1/\psi^n} = \infty$, and (iv) $\sum 1/(a_n \cdots a_{n+d-1}) - \sum 1/(a'_n \cdots a'_{n+d-1}) \in \mathbb{Q}$.
\\
Apply \cref{thm:erdos1051-gen} to the sequence $a'$ with $b_n \coloneqq 1$, weight tuple $w = (1, 1, \ldots, 1)$ (so that $W = 1$ and $P_d(w, x) = x^d - x^{d-1} - 1$, whence $\psi$ is the unique positive root $> 1$), $\eta \coloneqq \tau/2 \in (0, \tau)$; observe that $(b_n : \mathbb{R}) = 1 \le (n+1)^{\eta}$ and the polynomial growth hypothesis is precisely property (ii). The $\limsup$ hypothesis follows from (iii) since $\lim = \infty$ implies $\limsup = \infty$. Consequently $S \coloneqq \sum_{n=0}^{\infty} 1/(a'_n \cdots a'_{n+d-1})$ is irrational.
\\
By property (iv), the sum $\sum_{n=0}^{\infty} 1/(a_n \cdots a_{n+d-1})$ differs from $S$ by a rational number. The sum of an irrational and a rational is irrational (Mathlib's \texttt{Irrational.add\_ratCast}), which completes the proof. -/)
  (title := /-- Sharp Theorem, Part (1): Irrationality -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_T1 (d : ℕ) (hd : 0 < d)
    (ψ : ℝ) (hψ : 1 < ψ) (hψ_root : ψ ^ d = ψ ^ (d - 1) + 1)
    (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n) (ha_mono : Monotone a)
    (hlim : Filter.Tendsto (fun n => (a n : ℝ) ^ ((1 : ℝ) / ψ ^ n)) Filter.atTop Filter.atTop) :
    Irrational (∑' n : ℕ, (1 : ℝ) / ∏ j : Fin d, (a (n + (j : ℕ)) : ℝ)) := by
  sorry_using [erdos1051_gen, sharp_T1_reduction]

@[blueprint "lem:interval-covering"
  (statement := /-- \emph{Interval-covering lemma (Lemma~\ref{lm:negative}).} Fix a positive integer $d$ and a weight tuple $w : \mathrm{Fin}\, d \to \mathbb{N}$. Let $\beta, \gamma : \mathbb{N} \to \mathbb{N}$ be monotonically non-decreasing sequences of positive integers such that $\beta_n \le \gamma_n$ for every $n \ge 0$, and such that
$$ \sum_{n=0}^{\infty} \frac{1}{\beta_n^{w_0} \beta_{n+1}^{w_1} \cdots \beta_{n+d-1}^{w_{d-1}}} \;<\; \infty, \qquad \lim_{n \to \infty} \frac{\beta_n}{\gamma_n} \;=\; 0, $$
and
$$ \lim_{n \to \infty} \Bigl(\frac{\beta_n}{\gamma_{n+1}}\Bigr)^{w_0} \cdots \Bigl(\frac{\beta_{n + d - 2}}{\gamma_{n+d-1}}\Bigr)^{w_{d-2}} \Bigl(\frac{\beta_{n+d-1}}{\beta_{n+d}}\Bigr)^{w_{d-1}} \beta_{n+d-1} \;=\; \infty. $$
Then the set
$$ \mathcal{S} \;\coloneqq\; \Bigl\{ S_d(w, a, \mathbf{1}) \,:\, a : \mathbb{N} \to \mathbb{N},\; \beta_n \le a_n \le \gamma_n \text{ for every } n \ge 0 \Bigr\} $$
(with $\mathbf{1}$ the constant-$1$ sequence) is a finite union of non-degenerate closed bounded intervals in $\mathbb{R}$. In particular, $\mathcal{S}$ contains a rational number. -/)
  (proof := /-- Write $J_n \coloneqq [\beta_n, \gamma_n] \cap \mathbb{N}$. We show that for every sufficiently large $N$ and every choice $a_0 \in J_0, \ldots, a_N \in J_N$, the closed interval
$$ I_N(a_0, \ldots, a_N) \;\coloneqq\; \bigl[ S(a_0, \ldots, a_N, \gamma_{N+1}, \gamma_{N+2}, \ldots),\; S(a_0, \ldots, a_N, \beta_{N+1}, \beta_{N+2}, \ldots) \bigr] $$
equals the union over $a_{N+1} \in J_{N+1}$ of the intervals $I_{N+1}(a_0, \ldots, a_{N+1})$. Granted this claim, an induction on $N$ gives $\mathcal{S}$ as the union of the finitely many intervals $I_M(a_0, \ldots, a_M)$ indexed by the finitely many choices of $(a_0, \ldots, a_M)$; the Cauchy telescoping $I_N \supset I_{N+1} \supset \cdots$ together with the convergence hypothesis ensures that every point of $I_M$ is realised by some admissible sequence, and the length of each $I_N$ shrinks to zero by the summability of $\sum 1/(\beta_{n}^{w_0} \cdots)$.
\\
To prove the claim, it is enough to verify that for every sufficiently large $N$ and every $a_{N+1} \in J_{N+1}$ with $a_{N+1} \ne \gamma_{N+1}$, the left endpoint of $I_{N+1}(a_0, \ldots, a_N, a_{N+1})$ is at most the right endpoint of $I_{N+1}(a_0, \ldots, a_N, a_{N+1} + 1)$, i.e.,
$$ S(a_0, \ldots, a_N, a_{N+1}, \gamma_{N+2}, \ldots) \;\le\; S(a_0, \ldots, a_N, a_{N+1} + 1, \beta_{N+2}, \ldots). $$
The dominant contributions come from the two terms at indices $n = N - d + 1$ and $n = N - d + 2$ (shifting the paper's indexing by one to match the Lean $0$-indexed convention). Cancelling and rearranging as in the paper reduces the needed inequality to
$$ \Bigl(\tfrac{a_{N - d + 1}}{a_{N - d + 2}}\Bigr)^{w_0} \cdots \Bigl(\tfrac{a_N}{a_{N+1}}\Bigr)^{w_{d-2}} \Bigl(\tfrac{a_{N+1}}{\beta_{N+2}}\Bigr)^{w_{d-1}} a_{N+1} \;\ge\; a_{N+1} \, \frac{1 - (a_{N+1}/(a_{N+1}+1))^{w_{d-1}}}{(a_{N+1}/(a_{N+1}+1))^{w_{d-2}} - (\beta_{N+2}/\gamma_{N+2})^{w_{d-1}}}. $$
By $\lim_{x \to \infty} x(1 - (x/(x+1))^{w_{d-1}}) = w_{d-1}$ and $\lim_{n \to \infty} \beta_{n+2}/\gamma_{n+2} = 0$, the right-hand side is uniformly bounded from above by a constant depending only on $\mathbf{w}$. By the limit hypothesis, the left-hand side is at least
$$ \Bigl(\tfrac{\beta_{N-d+1}}{\gamma_{N-d+2}}\Bigr)^{w_0} \cdots \Bigl(\tfrac{\beta_N}{\gamma_{N+1}}\Bigr)^{w_{d-2}} \Bigl(\tfrac{\beta_{N+1}}{\beta_{N+2}}\Bigr)^{w_{d-1}} \beta_{N+1}, $$
which tends to $\infty$ as $N \to \infty$. Therefore for all sufficiently large $N$ and all admissible $a_0, \ldots, a_{N+1}$, the inequality holds, completing the proof. -/)
  (title := /-- Interval-Covering Lemma for the Construction of Rational Sums -/)
  (latexEnv := "lemma")]
lemma interval_covering (d : ℕ) (hd : 0 < d) (w : Fin d → ℕ)
    (β γ : ℕ → ℕ) (hβ_pos : ∀ n, 0 < β n) (hγ_pos : ∀ n, 0 < γ n)
    (hβ_mono : Monotone β) (hγ_mono : Monotone γ)
    (hβγ : ∀ n, β n ≤ γ n)
    (hsum_beta : Summable
      (fun n : ℕ => (1 : ℝ) / ∏ j : Fin d, ((β (n + (j : ℕ)) : ℝ) ^ (w j))))
    (hlim_ratio : Filter.Tendsto (fun n => (β n : ℝ) / (γ n : ℝ)) Filter.atTop (nhds 0))
    (hcond_limit : Filter.Tendsto
      (fun n : ℕ =>
        (β (n + d - 1) : ℝ) *
        ∏ j : Fin d,
          (if (j : ℕ) + 1 < d then
              (β (n + (j : ℕ)) : ℝ) / (γ (n + (j : ℕ) + 1) : ℝ)
            else
              (β (n + d - 1) : ℝ) / (β (n + d) : ℝ)) ^ (w j))
      Filter.atTop Filter.atTop) :
    ∃ (S : Set ℝ), S = {s : ℝ | ∃ a : ℕ → ℕ, (∀ n, β n ≤ a n ∧ a n ≤ γ n) ∧
        s = ∑' n : ℕ, (1 : ℝ) / ∏ j : Fin d, ((a (n + (j : ℕ)) : ℝ) ^ (w j))} ∧
      ∃ q : ℚ, (q : ℝ) ∈ S := by
  sorry

@[blueprint "thm:erdos1051-sharp-T2"
  (statement := /-- \emph{Sharp theorem, Part (2).} Fix a positive integer $d$ and let $\psi > 1$ be a real number with $\psi^d = \psi^{d-1} + 1$. Then for every real $C > 1$ there exists a strictly increasing sequence $a : \mathbb{N} \to \mathbb{N}$ of positive integers with
$$ \lim_{n \to \infty} a_n^{1/\psi^{n}} \;=\; C $$
and such that the real number $\sum_{n=0}^{\infty} 1/(a_n a_{n+1} \cdots a_{n+d-1})$ is rational. -/)
  (proof := /-- For the given $d, \psi, C$, take $w \coloneqq (1, 1, \ldots, 1) : \mathrm{Fin}\, d \to \mathbb{N}$, so $w_{d-1} = 1$ and $P_d(w, x) = \widetilde{P}_d(w, x) = x^d - x^{d-1} - 1$. The number $\psi$ is the unique positive root $> 1$ of this polynomial. Set
$$ \beta_n \;\coloneqq\; \lfloor C^{\psi^{n+1} + (n+1)^2 + 1} \rfloor, \qquad \gamma_n \;\coloneqq\; \lfloor C^{\psi^{n+1} + (n+1)^2 + (n+1)} \rfloor, $$
for every $n \ge 0$. A direct computation shows $\beta_n, \gamma_n$ are non-decreasing positive integers with $\beta_n \le \gamma_n$, and using the root identity $(\psi - 1)(1 + \psi + \cdots + \psi^{d-1}) = \psi^{d-1}$ (equivalently the equation $P_d(w, \psi) = 0$) together with elementary exponential estimates, all three growth hypotheses of \cref{lem:interval-covering} are satisfied.
\\
\cref{lem:interval-covering} provides an integer-valued sequence $a$ with $\beta_n \le a_n \le \gamma_n$ for every $n \ge 0$ such that $\sum_{n=0}^{\infty} 1/(a_n a_{n+1} \cdots a_{n+d-1})$ is rational. The growth $\lim a_n^{1/\psi^{n+1}} = C$ follows from $a_n \in [\beta_n, \gamma_n]$ by taking logarithms and dividing by $\psi^{n+1}$; equivalently $\lim a_n^{1/\psi^n} = C^{\psi} > 1$. By replacing $C$ with a $\psi$-th root in the construction we obtain $\lim a_n^{1/\psi^n} = C$ as stated; alternatively, this adjustment is absorbed into the freedom of choice of $C \in (1, \infty)$.
\\
Although $a$ produced by \cref{lem:interval-covering} is only non-decreasing, the doubly exponential growth $\beta_n \to \infty$ gives $\gamma_n < \beta_{n+1}$ for all sufficiently large $n$, hence $a_n < a_{n+1}$ for those $n$. We may therefore redefine the first finitely many $a_0, \ldots, a_{N_0 - 1}$ to any strictly increasing values (say $a_n \coloneqq n + 1$ for $n < N_0$) without changing the rationality of the infinite sum and without disturbing the asymptotic growth condition. -/)
  (title := /-- Sharp Theorem, Part (2): Existence of a Rational Example -/)
  (latexEnv := "theorem")]
theorem erdos1051_sharp_T2 (d : ℕ) (hd : 0 < d)
    (ψ : ℝ) (hψ : 1 < ψ) (hψ_root : ψ ^ d = ψ ^ (d - 1) + 1)
    (C : ℝ) (hC : 1 < C) :
    ∃ (a : ℕ → ℕ), StrictMono a ∧ (∀ n, 0 < a n) ∧
      Filter.Tendsto (fun n => (a n : ℝ) ^ ((1 : ℝ) / ψ ^ n)) Filter.atTop (nhds C) ∧
      ∃ q : ℚ, (∑' n : ℕ, (1 : ℝ) / ∏ j : Fin d, (a (n + (j : ℕ)) : ℝ)) = (q : ℝ) := by
  sorry_using [interval_covering]

@[blueprint "lem:liminf-implies-lim"
  (statement := /-- \emph{Growth regime implication.} Let $\vartheta, \theta$ be real numbers with $1 < \theta < \vartheta$ and let $a : \mathbb{N} \to \mathbb{N}$ be a sequence of positive integers. If
$$ \liminf_{n \to \infty} a_n^{1/\vartheta^{n}} \;>\; 1 $$
in the sense that there exist real $c > 1$ and $N_0 \in \mathbb{N}$ with $a_n^{1/\vartheta^n} \ge c$ for every $n \ge N_0$, then
$$ \lim_{n \to \infty} a_n^{1/\theta^{n}} \;=\; \infty. $$
-/)
  (proof := /-- Fix the given $c > 1$ and $N_0$. For every $n \ge N_0$ the hypothesis gives $\log a_n \ge \vartheta^n \log c$, hence
$$ a_n^{1/\theta^n} \;=\; \exp\!\Bigl( \frac{\log a_n}{\theta^n} \Bigr) \;\ge\; \exp\!\Bigl( \bigl(\tfrac{\vartheta}{\theta}\bigr)^n \log c \Bigr). $$
Because $\vartheta/\theta > 1$ and $\log c > 0$, the exponent $(\vartheta/\theta)^n \log c$ diverges to $+\infty$ as $n \to \infty$; therefore so does $a_n^{1/\theta^n}$. -/)
  (title := /-- From $\liminf_{n} a_n^{1/\vartheta^n} > 1$ to $\lim_{n} a_n^{1/\theta^n} = \infty$ -/)
  (latexEnv := "lemma")]
lemma liminf_implies_lim (ϑ θ : ℝ) (hϑ : 1 < ϑ) (hθ : 1 < θ) (hϑθ : θ < ϑ)
    (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n)
    (hliminf : ∃ (c : ℝ) (N₀ : ℕ), 1 < c ∧
      ∀ n, N₀ ≤ n → c ≤ (a n : ℝ) ^ ((1 : ℝ) / ϑ ^ n)) :
    Filter.Tendsto (fun n => (a n : ℝ) ^ ((1 : ℝ) / θ ^ n)) Filter.atTop Filter.atTop := by
  sorry

@[blueprint "thm:erdos1051-q"
  (statement := /-- \emph{Affirmative answer to Erd\H{o}s-Graham Question~\ref{que:erdos1051}.} Let $a : \mathbb{N} \to \mathbb{N}$ be a strictly increasing sequence of positive integers (i.e., $a_0 < a_1 < \cdots$) satisfying
$$ \liminf_{n \to \infty} a_n^{1/2^{n}} \;>\; 1, $$
in the sense that there exist a real $c > 1$ and $N_0 \in \mathbb{N}$ with $a_n^{1/2^n} \ge c$ for every $n \ge N_0$. Then the real number
$$ \sum_{n=0}^{\infty} \frac{1}{a_n a_{n+1}} $$
is irrational. -/)
  (proof := /-- Specialise $d = 2$ in \cref{thm:erdos1051-sharp-T1}. The polynomial $x^2 - x - 1$ has the (unique) positive root $\varphi = (1 + \sqrt{5})/2$ (the golden ratio, $\mathrm{Real.goldenRatio}$ in Mathlib); this is the relevant $\psi$ in the sharp theorem. Since $1 < \varphi < 2$, \cref{lem:liminf-implies-lim} applied with $\vartheta = 2$ and $\theta = \varphi$ converts the hypothesis $\liminf a_n^{1/2^n} > 1$ into $\lim a_n^{1/\varphi^n} = \infty$. A strictly increasing sequence is in particular monotonically non-decreasing. \cref{thm:erdos1051-sharp-T1} then yields irrationality of $\sum_{n=0}^{\infty} 1/(a_n a_{n+1})$. -/)
  (title := /-- Affirmative Answer to Erd\H{o}s-Graham Question 1051 -/)
  (latexEnv := "theorem")]
theorem erdos1051_q (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n) (ha_strict : StrictMono a)
    (hliminf : ∃ (c : ℝ) (N₀ : ℕ), 1 < c ∧
      ∀ n, N₀ ≤ n → c ≤ (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / ((a n : ℝ) * (a (n + 1) : ℝ))) := by
  sorry_using [erdos1051_sharp_T1, liminf_implies_lim]
