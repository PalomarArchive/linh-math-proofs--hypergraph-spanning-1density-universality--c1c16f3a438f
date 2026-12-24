# Simultaneous Rainbow and Uncoloured Spanning 1-Density Universality in Random k-Uniform Hypergraphs

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/hypergraph-spanning-1density-universality>
- **Source problem:** arXiv:1504.02243
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25365181>
- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-19-000298](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000298&version=1)
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

For fixed integers $k \ge 3$, $\Delta \ge 1$ and reals $\lambda, \varepsilon > 0$, let $G \sim G^{(k)}(n, p(n))$ with $p(n) \ge \min(1, n^{-1/\lambda + \varepsilon})$, carrying independent labels $U_e \in [0, 1]$ inducing uniform $Q$-colourings $\chi_Q(e) = \lceil Q U_e \rceil$. We prove that a.a.s., simultaneously for every $n$-vertex $k$-graph $H$ with $\Delta(H) \le \Delta$ and $m_1(H) \le \lambda$ and every $Q \ge 32 \Delta 11^{2k} \max(1, e(H))$, $(G, \chi_Q)$ contains a rainbow spanning copy of $H$; in particular, $G$ is spanning universal. This determines optimal spanning and rainbow thresholds up to $n^{o(1)}$ for bounded-degree (exponent $1/\lambda_{\max}(k, \Delta)$ beating Parczyk--Person's $1/\Delta$ by at least $k - 1$, with $1/\lambda_{\max}(k, \Delta) \sim k/\Delta$ as $\Delta \to \infty$ for fixed $k$), $d$-degenerate, $k$-partite, linear, high-Berge-girth (upper bound for $\Delta \ge 2$ and girth $g_0(\varepsilon)$ growing as $\varepsilon \to 0$), and incidence-planar $k$-graphs (lower bounds for $\Delta \ge 6$; for $k$-uniform $2$-spheres, $\Delta \ge 7$ and $\frac{k - 2}{\gcd(k - 2, 2)} \mid (n - 2)$). The proof combines a $\delta$-free polylogarithmic cover-probability inequality, rainbow layered-gadget pre-embedding, and the Lu--Sz\'ekely Local Lemma on random injections.

\setcounter{tocdepth}{1}

## Introduction

A central question in probabilistic combinatorics asks when the binomial random $k$-uniform hypergraph $G^{(k)}(n, p)$ on $[n] = \{1, \dots, n\}$ is *spanning universal* for a family of $n$-vertex $k$-uniform hypergraphs, meaning that asymptotically almost surely (a.a.s.) $G^{(k)}(n, p)$ simultaneously contains a spanning copy of every hypergraph in the family. For graphs ($k = 2$), this line of work progressed through Alon and F\"uredi~\cite{AlonFuredi1992}, Dellamonica, Kohayakawa, R\"odl, and Ruci\'nski~\cite{DKRR2015}, and Ferber and Nenadov~\cite{FerberNenadov2018}, culminating in the recent container-based theorem of Campos, Morris, Morris, and Riordan~\cite[Theorem~1.3]{CMMR2026}, which achieves $2$-density spanning universality at $p \ge n^{-1/\lambda + \varepsilon}$ whenever $m_2(H) \le \lambda$. In the same paper, Campos, Morris, Morris, and Riordan~\cite[Conjecture~5.1]{CMMR2026} conjectured the stronger $1$-density threshold for bounded-degree spanning graphs and reduced it~\cite[Theorem~5.3]{CMMR2026} to removing the $\delta$-dependence from the container-meets-Park--Pham cover-probability inequality of Campos and Cheng~\cite[Conjecture~1.3]{CamposCheng2026} and Campos and Samotij~\cite[Question~7.1]{CamposSamotij2026}, building on the Park--Pham proof of the Kahn--Kalai conjecture~\cite{KahnKalai2007,ParkPham2024}.

For $k$-uniform hypergraphs ($k \ge 3$), the gap between the known upper bound and the counting lower bound has remained much wider. Parczyk and Person~\cite[Theorem~1.2]{ParczykPerson2016} proved that $G^{(k)}(n, p)$ is a.a.s.\ spanning universal for all $n$-vertex $k$-graphs of maximum vertex degree at most $\Delta$ once $p \ge C (\ln n / n)^{1/\Delta}$, while noting~\cite[Section~5]{ParczykPerson2016} that any universal $k$-graph requires density $\Omega(n^{-k/\Delta})$, leaving a factor-of-$k$ exponent gap. For particular structured families such as $k$-uniform $2$-spheres, Parczyk and Person~\cite[Section~3.4, Corollary~3.6]{ParczykPerson2016} obtained the single-hypergraph embedding threshold $p = \omega(\Delta^{2k - 4} n^{-(k - 2)/2})$, without universality or rainbow guarantees. In this paper we resolve the spanning $1$-density universality problem for all $k \ge 3$ directly in the stronger simultaneous rainbow setting, closing the factor-of-$k$ exponent gap for bounded-degree $k$-graphs and determining the optimal thresholds up to $n^{o(1)}$ across bounded-degree, $d$-degenerate, $k$-partite, linear, high-girth, and incidence-planar hypergraphs.

### Definitions and notation

Throughout, $k \ge 3$ is a fixed integer and $K_n^{(k)} = \bigl([n], \binom{[n]}{k}\bigr)$ denotes the complete $k$-uniform hypergraph on $[n]$ ($n \ge k$). For a finite $k$-uniform hypergraph (or *$k$-graph*) $H = (V(H), E(H))$ with $E(H) \subseteq \binom{V(H)}{k}$, we write $v(H) = |V(H)|$, $e(H) = |E(H)|$, $d_H(x) = |\{e \in E(H) : x \in e\}|$, and $\Delta(H) = \max_{x \in V(H)} d_H(x)$ (with $\Delta(\emptyset) = 0$). Whenever $v(H) \ge 2$, the *$1$-density* of $H$ is
\begin{equation}
  m_1(H) \coloneqq \max_{\substack{F \subseteq H \\ v(F) \ge 2}} \frac{e(F)}{v(F) - 1},
\end{equation}
where $F \subseteq H$ ranges over all sub-hypergraphs of $H$ with $v(F) \ge 2$. Notice from~(eq:one-density) that $m_1(H) = 0$ if $e(H) = 0$, whereas if $e(H) \ge 1$ then any single edge witnesses $m_1(H) \ge 1/(k - 1)$, and the maximum defining $m_1(H)$ is unchanged when restricted either to isolate-free sub-hypergraphs ($e(F) \ge 1$, $V(F) = \bigcup_{e \in E(F)} e$) or to induced sub-hypergraphs $H[U]$ ($|U| \ge k$), since removing isolated vertices cannot decrease $e(F)/(v(F) - 1)$ and passing to $H[V(F)]$ can only add edges.

A $k$-graph $G$ on $[n]$ *contains a spanning copy* of an $n$-vertex $k$-graph $H$ (written $H \subseteq G$) if there exists a bijection $\phi \colon V(H) \to [n]$ with $\phi(e) \in E(G)$ for all $e \in E(H)$; given an edge colouring $\chi \colon E(G) \to [Q]$, the coloured hypergraph $(G, \chi)$ *contains a rainbow spanning copy* of $H$ if such a bijection $\phi$ maps $E(H)$ to edges of pairwise distinct colours. Simultaneous containment of all $n$-vertex $k$-graphs with $\Delta(H) \le \Delta$ and $m_1(H) \le \lambda$ is equivalent to simultaneous containment of the finite family
\begin{equation}
  \cU_n^{(k)}(\Delta, \lambda) \coloneqq \bigl\{H \text{ on } [n] : H \text{ is } k\text{-uniform},\; \Delta(H) \le \Delta,\; m_1(H) \le \lambda\bigr\}.
\end{equation}
To couple all palette sizes $Q \in \ZZ_{\ge 1}$ on a single probability space, we assign each $e \in \binom{[n]}{k}$ an independent uniform label $U_e \sim \Unif([0, 1])$, independent of $G$, and set $\chi_Q(e) \coloneqq \lceil Q U_e \rceil \in [Q]$ (with the convention $\lceil 0 \rceil = 1$). Each colour class in $[0, 1]$ has Lebesgue measure $1/Q$, so for every fixed $Q \ge 1$ the restriction of $\chi_Q$ to $E(G)$ is a uniformly random independent $Q$-colouring of $E(G)$.

We also recall the structured classes treated in Theorems~(thm:degen) and~(thm:structured). A $k$-graph $H$ is *$d$-degenerate* ($d \ge 1$) if every nonempty sub-hypergraph $F \subseteq H$ contains a vertex of degree at most $d$, equivalently if $V(H)$ admits an ordering $u_1, \dots, u_{v(H)}$ in which every backward degree $b_i = |\{e \in E(H) : u_i \in e \subseteq \{u_1, \dots, u_i\}\}|$ is at most $d$; write $\cD_n^{(k)}(\Delta, d)$ for the family of $d$-degenerate $k$-graphs on $[n]$ with maximum degree at most $\Delta$. A $k$-graph $H$ is *$k$-partite* if $V(H) = V_1 \sqcup \dots \sqcup V_k$ with $|e \cap V_j| = 1$ for every $e \in E(H)$ and $j \in [k]$.

The *bipartite incidence graph* $B(H)$ is the simple bipartite graph on $V(H) \sqcup E(H)$ joining $x$ to $e$ precisely when $x \in e$. The *Berge girth* of $H$ is $g(H) \coloneqq \frac{1}{2} \girth(B(H)) \in \ZZ_{\ge 2} \cup \{\infty\}$ (taking $\infty$ when $B(H)$ is acyclic), and $H$ is *linear* if $|e \cap e'| \le 1$ for distinct $e, e' \in E(H)$ (equivalently $g(H) \ge 3$). Finally, $H$ is *incidence-planar* if $B(H)$ is planar; this strictly contains every *$k$-face planar hypergraph* (distinct $k$-vertex sets of simple $k$-cycle faces of a plane graph) and every *$k$-uniform $2$-sphere* (all faces of a simple plane graph whose face boundaries are simple $k$-cycles with distinct vertex sets, as in Parczyk and Person~\cite[Section~3.4]{ParczykPerson2016}).

### Main results

Our headline theorem establishes simultaneous rainbow spanning $1$-density universality in $G^{(k)}(n, p)$ across all palette sizes above a linear threshold in $e(H)$.

**Theorem (Simultaneous rainbow spanning $1$-density universality).** 
Fix integers $k \ge 3$ and $\Delta \ge 1$, and real numbers $\lambda > 0$ and $\varepsilon > 0$. Set $C_{\mathrm{rbw}}(k, \Delta) \coloneqq 32 \Delta 11^{2k}$. Let $G \sim G^{(k)}(n, p(n))$ with $p(n) \ge \min(1, n^{-1/\lambda + \varepsilon})$, and let $\mathbf{U} = (U_e)_{e \in \binom{[n]}{k}} \sim \Unif([0, 1])^{\binom{[n]}{k}}$ be independent of $G$, inducing $\chi_Q(e) = \lceil Q U_e \rceil$ for each integer $Q \ge 1$. Then asymptotically almost surely as $n \to \infty$, simultaneously for every $n$-vertex $k$-uniform hypergraph $H$ satisfying $\Delta(H) \le \Delta$ and $m_1(H) \le \lambda$ and every integer $Q \ge C_{\mathrm{rbw}}(k, \Delta) \max(1, e(H))$, the coloured hypergraph $(G, \chi_Q)$ contains a rainbow spanning copy of $H$.

Forgetting the edge colours immediately yields uncoloured spanning $1$-density universality, extending the $k = 2$ conjecture of Campos, Morris, Morris, and Riordan~\cite[Conjecture~5.1]{CMMR2026} to all uniformities $k \ge 3$ and all positive densities $\lambda > 0$.

**Corollary (Uncoloured spanning $1$-density universality).** 
Fix integers $k \ge 3$ and $\Delta \ge 1$, and real numbers $\lambda > 0$ and $\varepsilon > 0$. If $p(n) \ge \min(1, n^{-1/\lambda + \varepsilon})$, then asymptotically almost surely as $n \to \infty$, $G^{(k)}(n, p(n))$ contains a spanning copy of every $n$-vertex $k$-uniform hypergraph $H$ with $\Delta(H) \le \Delta$ and $m_1(H) \le \lambda$.

**Proof.** 
Adjoin independent labels $\mathbf{U} \sim \Unif([0, 1])^{\binom{[n]}{k}}$ to $G \sim G^{(k)}(n, p(n))$. On the a.a.s.\ event of Theorem~(thm:rainbow-master), evaluating at $Q = \lceil C_{\mathrm{rbw}}(k, \Delta)\max(1, \Delta n / k) \rceil$ produces a rainbow---hence uncoloured---spanning copy of every $H \in \cU_n^{(k)}(\Delta, \lambda)$ in $G$.

\begin{remark*}[Scope of the archived Lean verification]
The archived Lean formalization referenced at the end of the paper verifies Corollary~(cor:uncoloured-master) for $k \ge 3$, $\Delta \ge 2$, $\lambda \ge 1$, and $p(n) \ge n^{-1/\lambda + \varepsilon}$, together with Theorem~(thm:cover-prob) and the uncoloured versions of Propositions~(prop:lemmaA) and~(prop:lemmaB) (using only standard Lean axioms). The simultaneous rainbow coupling of Theorem~(thm:rainbow-master), the sub-$1$ density and $\Delta = 1$ regimes, and the threshold deductions in Theorems~(thm:bounded-degree)--(thm:structured) are proved in this paper.
\end{remark*}

\begin{remark*}[Relation to companion paper]
The $\delta$-free polylogarithmic cover-probability inequality (Theorem~(thm:cover-prob)), the hard-core machinery in Section~(sec:cover-prob) (including Lemma~(lem:outer-tree) and Proposition~(prop:backward)), and the formula for $\lambda_{\max}(k, \Delta)$ in Theorem~(thm:bounded-degree)(1) are shared with the author's companion paper~\cite{Le2026Graphs} on spanning $1$-density universality in random graphs ($k = 2$). All proofs appear here in full for self-containment.
\end{remark*}

Covering sub-$1$ densities $\frac{1}{k - 1} \le \lambda < 1$ in Theorem~(thm:rainbow-master) is essential for hypergraphs: by Theorem~(thm:bounded-degree)(2) below, every $\Delta$-bounded $k$-graph satisfies $m_1(H) < 1$ whenever $1 \le \Delta \le k - 1$ (already at $(k, \Delta) = (3, 2)$, where the $2$-regular Pasch $3$-graph $P_6$ on $6$ vertices and $4$ edges attains $m_1(P_6) = 4/5 < 1$), and by Theorem~(thm:structured)(3) every incidence-planar $k$-graph for $k \ge 5$ satisfies $m_1(H) < \frac{2}{k - 2} \le \frac{2}{3} < 1$.

Our next three theorems determine the optimal spanning and rainbow spanning universality thresholds up to $n^{o(1)}$ for bounded-degree, $d$-degenerate, and structured hypergraph classes.

**Theorem (Optimal threshold for bounded-degree $k$-graphs).** 
Fix integers $k \ge 3$ and $\Delta \ge 1$. Let $v_0 = v_0(k, \Delta) \ge k$ be the unique integer satisfying $\binom{v_0 - 1}{k - 1} \le \Delta < \binom{v_0}{k - 1}$, set $v_1 = v_1(k, \Delta) \coloneqq k \lceil (v_0 + 1) / k \rceil$, and define
\[
  \lambda_{\max}(k, \Delta) \coloneqq \sup\bigl\{m_1(H) : H \text{ is a finite } k\text{-graph with } \Delta(H) \le \Delta\bigr\}.
\]
Then the following hold.

- $\lambda_{\max}(k, \Delta)$ is attained as a maximum by an explicit finite $1$-balanced $k$-graph $F^*$ on $v^* \in \{v_0, \dots, v_1\}$ vertices with $\Delta(F^*) \le \Delta$, and equals
\begin{equation}
  \lambda_{\max}(k, \Delta) = \max\!\left(\frac{\binom{v_0}{k}}{v_0 - 1},\; \max_{v_0 + 1 \le v \le v_1} \frac{\lfloor \Delta v / k \rfloor}{v - 1}\right) \ge \frac{1}{k - 1}.
\end{equation}

- We have $\lambda_{\max}(k, 1) = \frac{1}{k - 1}$, $\lambda_{\max}(k, k - 1) = \frac{2k - 2}{2k - 1} < 1$ (in particular $\lambda_{\max}(3, 2) = \frac{4}{5}$), and $\lambda_{\max}(k, k) = \frac{k + 1}{k} > 1$; hence $\lambda_{\max}(k, \Delta) < 1$ if and only if $1 \le \Delta \le k - 1$.

- We have
\[
  \frac{\Delta}{k} < \frac{\Delta v_1}{k(v_1 - 1)} \le \lambda_{\max}(k, \Delta) \le \frac{\Delta v_0}{k(v_0 - 1)} \le \frac{\Delta}{k - 1},
  \qquad
  \frac{1}{\lambda_{\max}(k, \Delta)} \ge \frac{k - 1}{\Delta} \ge \frac{2}{\Delta} > \frac{1}{\Delta},
\]
and as $\Delta \to \infty$ with $k \ge 3$ fixed,
\[
  \frac{1}{\lambda_{\max}(k, \Delta)} = \frac{k}{\Delta}\!\left(1 - \frac{1}{((k - 1)!)^{1/(k - 1)}} \Delta^{-1/(k - 1)} + O_k\bigl(\Delta^{-2/(k - 1)}\bigr)\right) \sim \frac{k}{\Delta},
\]
improving the exponent $1/\Delta$ of Parczyk and Person~\cite[Theorem~1.2]{ParczykPerson2016} by at least a factor $k - 1 \ge 2$ for every $(k, \Delta)$ and asymptotically by a factor of $k$.

- For every $\varepsilon > 0$, if $p(n) \ge \min(1, n^{-1/\lambda_{\max}(k, \Delta) + \varepsilon})$, then a.a.s.\ $(G^{(k)}(n, p(n)), \chi_Q)$ contains a rainbow (and uncoloured) spanning copy of every $n$-vertex $k$-graph $H$ with $\Delta(H) \le \Delta$ simultaneously across all $Q \ge C_{\mathrm{rbw}}(k, \Delta) \max(1, e(H))$. Conversely, the $n$-vertex $F^*$-factor $H_n^* \coloneqq \lfloor n / v^* \rfloor F^* \sqcup \overline{K}_{n \bmod v^*}$ ($n \ge v^*$) satisfies $\Delta(H_n^*) \le \Delta$ and
\begin{equation}
  \PP\bigl(H_n^* \subseteq G^{(k)}(n, p)\bigr) \le 2 v^*\,\bigl(n^{1/\lambda_{\max}(k, \Delta)} p\bigr)^{e(F^*)},
\end{equation}
which tends to $0$ whenever $p = o(n^{-1/\lambda_{\max}(k, \Delta)})$. Thus both the spanning and rainbow spanning universality thresholds equal $p = n^{-1/\lambda_{\max}(k, \Delta) + o(1)}$.

**Theorem (Thresholds and exceedance dichotomy for $d$-degenerate $k$-graphs).** 
Fix integers $k \ge 3$ and $d \ge 1$.

- Every finite $d$-degenerate $k$-graph $F$ on $v \ge k$ vertices satisfies
\[
  e(F) \le \sum_{i = k}^v \min\!\left(d,\; \binom{i - 1}{k - 1}\right) \le d(v - k) + 1 < d(v - 1),
\]
so $m_1(H) < d$ for every finite $d$-degenerate $k$-graph $H$. Consequently, for every fixed $\Delta \ge 1$ and $\varepsilon > 0$, if $p(n) \ge \min(1, n^{-1/d + \varepsilon})$, then a.a.s.\ $(G^{(k)}(n, p(n)), \chi_Q)$ contains a rainbow (and uncoloured) spanning copy of every $H \in \cD_n^{(k)}(\Delta, d)$ across all $Q \ge C_{\mathrm{rbw}}(k, \Delta) \max(1, e(H))$.

- Set $s \coloneqq 2 d + k$. For every $n \ge s$, there exists an explicit $H_n \in \cD_n^{(k)}(k d, d)$ with $e(H_n) = d(n - s)$ such that $\PP(H_n \subseteq G^{(k)}(n, p)) \le e n^{s + 1} e^{-n} = o(1)$ for every $p \le n^{-1/d}$. Thus for every $\Delta \ge k d$, the optimal spanning and rainbow spanning universality threshold for $\cD_n^{(k)}(\Delta, d)$ is $p = n^{-1/d + o(1)}$.

- Define $\lambda_{\mathrm{degen}}(k, \Delta, d) \coloneqq \sup\{m_1(H) : H \text{ finite } d\text{-degenerate } k\text{-graph},\; \Delta(H) \le \Delta\}$. Then $\lambda_{\mathrm{degen}}(k, \Delta, d) = \lambda_{\max}(k, \Delta)$ for $1 \le \Delta \le d$, $\lambda_{\mathrm{degen}}(k, \Delta, d) \in [\Delta/k, d)$ strictly for $d < \Delta < k d$, and $\lambda_{\mathrm{degen}}(k, \Delta, d) = d$ for $\Delta \ge k d$. For all $(k, \Delta, d)$, the optimal spanning and rainbow spanning universality threshold of $\cD_n^{(k)}(\Delta, d)$ is $p = n^{-1/\lambda_{\mathrm{degen}}(k, \Delta, d) + o(1)}$. Without a maximum-degree bound, the $1$-degenerate $(k - 1)$-codegree star $S_n^{(k)}$ on $[n]$ with edges $\{\{1, \dots, k - 1, u\} : k \le u \le n\}$ satisfies $m_1(S_n^{(k)}) < 1$ yet $\PP(S_n^{(k)} \subseteq G^{(k)}(n, p)) \le \binom{n}{k - 1} p^{n - k + 1} = o(1)$ for every $p \le n^{-c}$ ($c > 0$).

- For $d < \Delta < k d$, set $g \coloneqq \gcd(\Delta, k)$,
\begin{equation}
  \psi_\infty(t; k, d) \coloneqq
  \begin{cases}
    (1 + t) d, & 0 \le t \le k - 2, \\
    (k - 1) d + \min\bigl(d, \binom{t}{k - 1}\bigr), & t \ge k - 1,
  \end{cases}
\end{equation}
and $\beta_\infty(k, \Delta, d) \coloneqq \min_{m \ge 1}\bigl(\sum_{t = 0}^{m - 1} \psi_\infty(t; k, d) - (m - 1)\Delta\bigr)$. Whenever $\beta_\infty(k, \Delta, d) < g$, we have $\lambda_{\mathrm{degen}}(k, \Delta, d) = \Delta/k$ (with $e(F)/(v(F) - 1) < \Delta/k$ for every finite $F$ whenever $\beta_\infty < 0$); in particular $\lambda_{\mathrm{degen}}(k, \Delta, d) = \Delta/k$ for all $k \ge 4$ with $3 d \le \Delta < k d$ and all $k = 3, d \ge 3$ with $\lceil (5 d + 1)/2 \rceil \le \Delta < 3 d$. Conversely, for all $k \ge 4$ and $d < \Delta < k d$,
\begin{equation}
  \lambda_{\mathrm{degen}}(k, \Delta, d) > \frac{\Delta}{k}
  \quad\text{if and only if}\quad
  \Delta < 3 d \;\text{ and }\; \min(d, 3 d - \Delta) \ge \gcd(\Delta, k),
\end{equation}
and for $k = 3$ with $d < \Delta \le 2 d + 1$, $\lambda_{\mathrm{degen}}(3, \Delta, d) > \Delta/3$ if and only if $d \ge \gcd(\Delta, 3)$ (unconditional at $\Delta = 2 d + 1$, $d \ge 2$).

**Theorem (Exact thresholds for structured $k$-graph classes).** 
Fix integers $k \ge 3$ and $\Delta \ge 1$.

- *($k$-partite $k$-graphs.)* Put $s_0 \coloneqq \lfloor \Delta^{1/(k - 1)} \rfloor \ge 1$ and let $\lambda_{k\text{-}\mathrm{part}}(k, \Delta)$ be the supremum of $m_1(H)$ over all finite $k$-partite $k$-graphs $H$ with $\Delta(H) \le \Delta$. Then $\lambda_{k\text{-}\mathrm{part}}(k, \Delta)$ is attained by an explicit finite $1$-balanced $k$-partite $k$-graph $F_{\mathrm{part}}^*$ and equals
\begin{equation}
  \lambda_{k\text{-}\mathrm{part}}(k, \Delta) = \max\!\left(\frac{s_0^k}{k s_0 - 1},\; \frac{\Delta(s_0 + 1)}{k(s_0 + 1) - 1}\right) \ge \frac{1}{k - 1}.
\end{equation}
Both the spanning and rainbow spanning universality thresholds for $n$-vertex $k$-partite $k$-graphs with $\Delta(H) \le \Delta$ equal $p = n^{-1/\lambda_{k\text{-}\mathrm{part}}(k, \Delta) + o(1)}$.

- *(Linear and high-Berge-girth $k$-graphs.)* Let $\lambda_{\mathrm{lin}}(k, \Delta)$ be the supremum of $m_1(H)$ over all finite linear $k$-graphs $H$ with $\Delta(H) \le \Delta$. Then $\lambda_{\mathrm{lin}}(k, \Delta)$ is attained by a finite $1$-balanced linear $k$-graph $F_{\mathrm{lin}}^*$, satisfies
\begin{equation}
  \frac{\Delta}{k} < \lambda_{\mathrm{lin}}(k, \Delta) \le \frac{(k - 1)\Delta + 1}{k(k - 1)} = \frac{\Delta}{k} + \frac{1}{k(k - 1)}
\end{equation}
with equality on the right if and only if a Steiner system $S\bigl(2, k, (k - 1)\Delta + 1\bigr)$ exists, and pins both spanning and rainbow spanning universality thresholds for linear $k$-graphs with $\Delta(H) \le \Delta$ at $p = n^{-1/\lambda_{\mathrm{lin}}(k, \Delta) + o(1)}$. Moreover, for every $\Delta \ge 2$ and $\varepsilon > 0$, putting $g_0 \coloneqq \max(2, \lceil \frac{2 k}{\Delta \varepsilon} \rceil)$, every $k$-graph $H$ with $\Delta(H) \le \Delta$ and $g(H) \ge g_0$ satisfies $m_1(H) \le \frac{\Delta}{k}\frac{g_0}{g_0 - 1}$, yielding a.a.s.\ spanning and rainbow spanning universality at $p(n) \ge \min(1, n^{-k/\Delta + \varepsilon})$; conversely, for every fixed $g_0 \ge 2$ and all $n \ge 2 k \max(g_0, 3) + k$, there exists a simple $n$-vertex $k$-graph $H_n$ with $\Delta(H_n) \le \Delta$, $g(H_n) \ge g_0$, and $e(H_n) \ge \frac{\Delta}{k} n - O_{k, \Delta, g_0}(1)$ such that $\PP(H_n \subseteq G^{(k)}(n, p)) = o(1)$ for every $p \le n^{-k/\Delta}$.

- *(Incidence-planar $k$-graphs and $k$-uniform $2$-spheres.)* Every finite incidence-planar $k$-graph $H$ satisfies $e(F) \le \frac{2 v(F) - 4}{k - 2}$ for all $F \subseteq H$ ($v(F) \ge 2$) and hence $m_1(H) < \frac{2}{k - 2}$, yielding a.a.s.\ simultaneous spanning and rainbow spanning universality for all $n$-vertex incidence-planar $k$-graphs with $\Delta(H) \le \Delta$ at $p(n) \ge \min(1, n^{-(k - 2)/2 + \varepsilon})$ (upgrading Parczyk and Person~\cite[Section~3.4, Corollary~3.6]{ParczykPerson2016} from single spheres to simultaneous rainbow universality). Conversely, for every $\Delta \ge 6$ and $n \ge 4 k$ there exists an explicit $n$-vertex $k$-face planar hypergraph $H_n$ with $\Delta(H_n) \le 6$ and $e(H_n) \ge \frac{2}{k - 2} n - 8$ satisfying $\PP(H_n \subseteq G^{(k)}(n, p)) = o(1)$ for every $p \le n^{-(k - 2)/2}$. Likewise, for every $\Delta \ge 7$ and every admissible $n \ge 30 k$ with $\frac{k - 2}{\gcd(k - 2, 2)} \mid (n - 2)$, there exists an explicit spanning $k$-uniform $2$-sphere $S_n^{(k)}$ with $\Delta(S_n^{(k)}) \le 7$ and $e(S_n^{(k)}) = \frac{2 n - 4}{k - 2}$ satisfying $\PP(S_n^{(k)} \subseteq G^{(k)}(n, p)) = o(1)$ for every $p \le n^{-(k - 2)/2}$, pinning the optimal threshold at $p = n^{-(k - 2)/2 + o(1)}$.

The probabilistic engine driving the second-round exposure in Theorem~(thm:rainbow-master) is a general $\delta$-free polylogarithmic cover-probability inequality for bounded-rank hypergraphs. For a finite ground set $V_0$ and a set family $\cF \subseteq 2^{V_0} \setminus \{\emptyset\}$, write $\cI(\cF) \coloneqq \{W \subseteq V_0 : E \nsubseteq W \text{ for all } E \in \cF\}$ for the family of $\cF$-independent subsets, let $V_p = V_p(V_0) \subseteq V_0$ retain each element independently with probability $p \in (0, 1)$, and set $M_p(\cF) \coloneqq -\ln \PP(V_p \in \cI(\cF))$. A family $\cC \subseteq 2^{V_0} \setminus \{\emptyset\}$ *covers* $\cF$ if every $E \in \cF$ contains some $S \in \cC$; for $q > 0$, define $w_q(\cC) \coloneqq \sum_{S \in \cC} q^{|S|}$ and $\tau_q(\cF) \coloneqq \min\{w_q(\cC) : \cC \subseteq 2^{V_0} \setminus \{\emptyset\} \text{ covers } \cF\}$ (with $\tau_q(\emptyset) = 0$).

**Theorem ($\delta$-free polylogarithmic cover-probability inequality).** 
Set $C_0 \coloneqq 4 \times 10^5$. Let $V_0$ be a finite set, let $r \ge 1$ be an integer, and let $\cF \subseteq 2^{V_0} \setminus \{\emptyset\}$ be an $r$-bounded hypergraph ($|E| \le r$ for all $E \in \cF$). Put $V_{\mathrm{act}}(\cF) \coloneqq \bigcup_{E \in \cF} E$ and $N \coloneqq \max(2, |V_{\mathrm{act}}(\cF)|)$. For every $q > 0$ and every $p \in (0, 1)$ satisfying
\begin{equation}
  p \ge \min\bigl(30 r,\; C_0 (\ln N)^2 \ln(e r)\bigr) q,
\end{equation}
we have
\begin{equation}
  M_p(\cF) \ge \frac{2(-\ln(1 - p))}{3 q} \tau_q(\cF) \ge \frac{2 p}{3 q} \tau_q(\cF),
\end{equation}
or equivalently $\PP(V_p \in \cI(\cF)) \le (1 - p)^{\frac{2}{3 q} \tau_q(\cF)} \le \exp\bigl(-\frac{2 p}{3 q} \tau_q(\cF)\bigr)$.

### Proof architecture

To prove Theorem~(thm:rainbow-master), we couple $G \supseteq G_1 \cup G_2$ with two independent copies $G_1, G_2 \sim G^{(k)}(n, p_1)$ ($p_1 \approx \frac{1}{2} n^{-1/\lambda + \varepsilon_0}$) and separate four mechanisms that answer complementary obstructions. A naive one-round application of Theorem~(thm:cover-prob) to the family $\cF_H$ of copies of $H$ in $K_n^{(k)}$ fails on a spanning $F^*$-factor ($e(F^*)/(v(F^*) - 1) = \lambda$): for any $q \le p = n^{-1/\lambda + \varepsilon}$, the family of all copies of $F^*$ containing a single host vertex $x_0$ covers $\cF_H$ with weight $O_{F^*}(n^{v(F^*) - 1} q^{e(F^*)})$, capping Theorem~(thm:cover-prob)'s lower bound $\frac{2 p}{3 q} \tau_q(\cF_H)$ at $O_{F^*}(n^{v(F^*) - 1} p q^{e(F^*) - 1}) \le O_{F^*}(n^{\varepsilon e(F^*)}) \ll n$ whenever $\varepsilon < 1/e(F^*)$. Conversely, forward finishing of partial components fails at $p = n^{-1/\lambda + \varepsilon}$: leaving even a single vertex of a $K_4^{(3)}$-component ($\lambda = 4/3$) for a fresh second round requires three incident hyperedges and has expected completions at most $n p^3 = n^{-5/4 + 3\varepsilon} \to 0$.

Instead, Section~(sec:preembed) uses the first round $G_1$ to pre-embed bounded-size $t$-layered $2$-section gadgets ($t = \lceil 2/\varepsilon' \rceil + 1$) enveloping any set $X$ of up to $\delta n = n^{1 - \varepsilon'}$ heavy cover roots into their $2$-section interiors $\phi_0(W_\bullet)$, using constant-fraction reserved colour slices $Q_1^{(Q)} \sqcup \dots \sqcup Q_s^{(Q)}$ and a single-valued hybrid Bernoulli domination lemma. Conditioned on this pre-embedding and elementary colour concentration on $\mathbf{U}$, Section~(sec:cover-bound) applies the Lu--Sz\'ekely Local Lemma on $\Inj(U, V)$ (splitting sparse $e(H) \le n/(4k)$ from dense $e(H) > n/(4k)$ hypergraphs) to prove a deterministic lower bound $\tau_q(\cF_{H, \chi_Q}(G_1)) \ge \frac{2}{k} n^{1 - \varepsilon'}$ at $q = n^{-6\varepsilon'} p_1$ for every uncovered rainbow residual hypergraph.

Section~(sec:cover-prob) proves Theorem~(thm:cover-prob) via a $\gamma$-thinning hard-core potential, a unified cliff-switching family, and a two-rule outer decision tree; crucially, the $\delta$-free ratio $p_1 / q = n^{6\varepsilon'}$, which exceeds $C_0 (\ln N)^2 \ln(e r)$ for large $n$, amplifies $\tau_q$ into $M_{p_1} \ge \frac{4}{3k} n^{1 + 5\varepsilon'}$, which beats the $(\Delta + 1) n \ln n$ union bound over all $H \in \cU_n^{(k)}(\Delta, \lambda)$ and all $Q < n^{2k + 1}$ in Section~(sec:master-proof), while strict uniform separation $|U_e - U_{e'}| > n^{-(2k + 1)}$ handles all $Q \ge n^{2k + 1}$ simultaneously. Finally, Section~(sec:thresholds) combines Theorem~(thm:rainbow-master) with an elementary switching observation and explicit extremal constructions to establish Theorems~(thm:bounded-degree)--(thm:structured).

## Proof of Theorem~(thm:cover-prob
)

We prove Theorem~(thm:cover-prob) from first principles via the hard-core probability measure on independent sets. In the $\delta$-dependent cover-probability inequalities of Campos--Cheng~\cite[Theorem~1.2]{CamposCheng2026} and Campos--Morris--Morris--Riordan~\cite[Theorem~2.1 and Section~5.1]{CMMR2026}, the normalized cover-weight parameter $\delta \in (0, 1/2)$ defined by $w_q(\cC) \ge 4\delta q N$ requires $p/q \ge \frac{2^{12}\ln(1/\delta)}{\delta}(\ln N)(\ln r)$, growing inversely in $\delta$. In our $1$-density regime on $N = \binom{n}{k} = \Theta(n^k)$, where Section~(sec:master-proof) sets $\varepsilon' = \varepsilon_0/10$, $p_1 = \Theta(n^{-1/\lambda + 10\varepsilon'})$, and $q = n^{-6\varepsilon'} p_1 = \Theta(n^{-1/\lambda + 4\varepsilon'})$, substituting Proposition~(prop:lemmaB)'s guaranteed cover bound $\tau_q = \frac{2}{k} n^{1 - \varepsilon'}$ into $4\delta q N \le \tau_q$ forces $\delta \le \Theta(n^{1 - \varepsilon'}/(q n^k)) = \Theta(n^{-(k - 1) + 1/\lambda - 5\varepsilon'})$, so $1/\delta = \Omega(n^{k - 1 - 1/\lambda + 5\varepsilon'})$ polynomially exceeds the available ratio $p_1/q = n^{6\varepsilon'}$ whenever $\lambda > 1/(k - 1)$ and $\varepsilon'$ is small (blocking the $1$-density threshold, just as Campos, Morris, Morris, and Riordan~\cite[Section~5.1]{CMMR2026} note for $k = 2$, $\lambda > 1$). Our multi-sub-step backward induction removes all $\delta$-dependence and needs only $p_1/q \ge C_0 (\ln N)^2 \ln(e r)$.

Throughout this section, for a finite ground set $V$, an integer $j \ge 0$, and a hypergraph $\cH \subseteq 2^V \setminus \{\emptyset\}$, we write $\binom{|V|}{\le j} \coloneqq \sum_{b = 0}^j \binom{|V|}{b}$ and $\Min(\cA) \coloneqq \{A \in \cA : \text{no } A' \in \cA \text{ satisfies } A' \subsetneq A\}$. For $\rho \in (0, 1)$, put $\lambda_\rho \coloneqq \rho/(1 - \rho) > 0$, define the partition function $Z_{\cH}(\lambda_\rho) \coloneqq \sum_{Y \in \cI(\cH)} \lambda_\rho^{|Y|} \ge 1$, and let $\mu_\rho^{\cH}(Y) \coloneqq \lambda_\rho^{|Y|} / Z_{\cH}(\lambda_\rho)$ be the hard-core measure on $\cI(\cH)$, so that $e^{-M_\rho(\cH)} = \PP(V_\rho(V) \in \cI(\cH)) = (1 - \rho)^{|V|} Z_{\cH}(\lambda_\rho)$. For $Y \in \cI(\cH)$ let
\[
  U_{\cH}(Y) \coloneqq \{u \in V \setminus Y : Y \cup \{u\} \notin \cI(\cH)\}
\]
be the set of vertices blocked by $Y$. For $I \subseteq V$ and $v \in V$, set $p_I^{\cH, \rho} \coloneqq \PP_{Y \sim \mu_\rho^{\cH}}(I \subseteq Y)$, $b_v(\cH, \rho) \coloneqq \PP_{Y \sim \mu_\rho^{\cH}}(v \in U_{\cH}(Y))$, $B_\rho(\cH) \coloneqq \sum_{v \in V} b_v(\cH, \rho) = \EE_{\mu_\rho^{\cH}}[|U_{\cH}(Y)|]$, and the nonnegative entropy defect
\begin{equation}
  \widetilde{D}(\cH, \rho) \coloneqq B_\rho(\cH) - \frac{M_\rho(\cH)}{-\ln(1 - \rho)}.
\end{equation}
For $x \in [0, 1]$ and $y \in (0, 1)$, denote binary relative entropy by $\dkl(x \| y) \coloneqq x \ln(x/y) + (1 - x) \ln((1 - x)/(1 - y))$ (with $0 \ln 0 = 0$).

### Hard-core calculus, small-edge bound, uniform sprinkling, and thinning

The quantity $B_\rho(\cH)$ acts as the exact derivative of $M_\rho(\cH)$ in the reparametrized variable $u = -\ln(1 - \rho)$, and bounds the average slope $M_\rho(\cH)/u$ from above via the chain rule for relative entropy.

**Lemma (Hard-core detailed balance and KL monotonicity).** 
For every finite set $V$, every $\cH \subseteq 2^V \setminus \{\emptyset\}$, and every $\rho \in (0, 1)$, the following hold.

- For each $v \in V$, $b_v(\cH, \rho) = 1 - p_{\{v\}}^{\cH, \rho} / \rho \in [0, 1]$ (in particular $p_{\{v\}}^{\cH, \rho} \le \rho$), and $B_\rho(\cH) = |V| - \EE_{\mu_\rho^{\cH}}[|Y|] / \rho$.

- We have $\frac{d}{d\rho} M_\rho(\cH) = \frac{B_\rho(\cH)}{1 - \rho}$, and $h_{\cH}(u) \coloneqq M_{1 - e^{-u}}(\cH)$ is differentiable on $(0, \infty)$ with $h_{\cH}'(u) = B_{1 - e^{-u}}(\cH)$.

- We have $M_\rho(\cH) \le (-\ln(1 - \rho)) B_\rho(\cH)$ (hence $0 \le \widetilde{D}(\cH, \rho) \le B_\rho(\cH)$ in~(eq:entropy-defect)), and the map $\rho \mapsto M_\rho(\cH) / (-\ln(1 - \rho))$ is nondecreasing on $(0, 1)$.

**Proof.** 
For (1), fix $v \in V$ and partition $\cI(\cH)$ into the three subsets
\begin{gather*}
  \cI_v^{\mathrm{in}} \coloneqq \{Y \in \cI(\cH) : v \in Y\}, \qquad
  \cI_v^{\mathrm{blk}} \coloneqq \{Y \in \cI(\cH) : v \in U_{\cH}(Y)\}, \\
  \cI_v^{\mathrm{free}} \coloneqq \{Y \in \cI(\cH) : v \notin Y \text{ and } Y \cup \{v\} \in \cI(\cH)\}.
\end{gather*}
Because $\cI(\cH)$ is downward closed, $Y \mapsto Y \setminus \{v\}$ bijects $\cI_v^{\mathrm{in}}$ onto $\cI_v^{\mathrm{free}}$ with $\mu_\rho^{\cH}(Y) = \lambda_\rho \mu_\rho^{\cH}(Y \setminus \{v\})$. Thus $\mu_\rho^{\cH}(\cI_v^{\mathrm{free}}) = \frac{1 - \rho}{\rho} p_{\{v\}}^{\cH, \rho}$, and summing the three parts gives $1 = p_{\{v\}}^{\cH, \rho} / \rho + b_v(\cH, \rho)$ (including when $\{v\} \in \cH$, where $p_{\{v\}}^{\cH, \rho} = 0$ and $b_v(\cH, \rho) = 1$). Summing over $v \in V$ gives the identity for $B_\rho(\cH)$.

For (2), differentiating $M_\rho(\cH) = -|V| \ln(1 - \rho) - \ln Z_{\cH}(\lambda_\rho)$ with respect to $\rho$ via $\frac{d\lambda_\rho}{d\rho} = (1 - \rho)^{-2}$ and $\frac{d}{d\lambda_\rho} \ln Z_{\cH}(\lambda_\rho) = \lambda_\rho^{-1} \EE_{\mu_\rho^{\cH}}[|Y|]$ gives $\frac{d}{d\rho} M_\rho(\cH) = B_\rho(\cH) / (1 - \rho)$. Substituting $t(u) = 1 - e^{-u}$ (with $t'(u) = 1 - t(u)$) yields $h_{\cH}'(u) = B_{1 - e^{-u}}(\cH)$.

For (3), enumerate $V = \{v_1, \dots, v_m\}$ (trivial if $m = 0$) and put $V_{<j} = \{v_1, \dots, v_{j - 1}\}$ and $V_{\ge j} = \{v_j, \dots, v_m\}$. Since $\mu_\rho^{\cH}(Y) / \PP(V_\rho = Y) = e^{M_\rho(\cH)}$ for every $Y \in \cI(\cH)$, the chain rule for relative entropy yields
\[
  M_\rho(\cH) = \KL\bigl(\mu_\rho^{\cH} \,\|\, V_\rho\bigr) = \sum_{j = 1}^m \EE_{Y_{<j} \sim \mu_\rho^{\cH}}\!\Bigl[\dkl\bigl(q_j(Y_{<j}) \,\|\, \rho\bigr)\Bigr],
\]
where $Y_{<j} = Y \cap V_{<j}$ and $q_j(Y_{<j}) = \PP_{\mu_\rho^{\cH}}(v_j \in Y \mid Y \cap V_{<j} = Y_{<j})$. Conditioning $Y \cap V_{\ge j}$ on a positive-probability prefix $Y_{<j} \in \cI(\cH)$ yields $\mu_\rho^{\cH'}$ on $V_{\ge j}$ for $\cH' = \Min\{E \setminus Y_{<j} : E \in \cH,\, E \cap V_{<j} \subseteq Y_{<j}\}$, so part~(1) forces $q_j(Y_{<j}) \in [0, \rho]$. By convexity of $x \mapsto \dkl(x \| \rho)$ on $[0, \rho]$ (with endpoints $\dkl(\rho \| \rho) = 0$ and $\dkl(0 \| \rho) = -\ln(1 - \rho)$), we have $\dkl(x \| \rho) \le (1 - x/\rho)(-\ln(1 - \rho))$ on $[0, \rho]$. Taking expectations and summing over $j$ gives $M_\rho(\cH) \le (-\ln(1 - \rho)) B_\rho(\cH)$, so $\frac{d}{d\rho}\bigl(M_\rho(\cH) / (-\ln(1 - \rho))\bigr) = \frac{B_\rho(\cH)(-\ln(1 - \rho)) - M_\rho(\cH)}{(1 - \rho)(\ln(1 - \rho))^2} \ge 0$.

When the ratio $\rho / q$ exceeds a constant multiple of the maximum edge size $r_0$, a direct bijection between minimal residual fragments and blocked configurations turns $B_t(\cG)$ into an upper bound on $\tau_q(\cG)$, and the mean value theorem in $u$ converts $B_{t_*}(\cG)$ into $M_\rho(\cG)$. This gives both the base case of the backward induction and the small-rank exponential tail used in Section~(sec:preembed).

**Lemma (Small-edge $u$-MVT inequality).** 
Let $\cG \subseteq 2^V \setminus \{\emptyset\}$ be an $r_0$-bounded hypergraph ($r_0 \ge 1$) on a finite set $V$, let $q > 0$, $K_{\mathrm{sr}} > 0$, and $\theta \in (0, 1)$, and let $\rho \in (0, 1)$ satisfy $\rho \ge K_{\mathrm{sr}} r_0 q$. Then
\begin{equation}
  M_\rho(\cG) \ge (1 - \theta) e^{-\frac{r_0 - 1}{\theta K_{\mathrm{sr}} r_0}} \frac{-\ln(1 - \rho)}{q} \tau_q(\cG)
  \ge \frac{-\ln(1 - \rho)}{A_\theta(K_{\mathrm{sr}}) q} \tau_q(\cG),
  \qquad A_\theta(K_{\mathrm{sr}}) \coloneqq \frac{e^{1 / (\theta K_{\mathrm{sr}})}}{1 - \theta}.
\end{equation}
In particular:

- for $K_{\mathrm{sr}} = 3600$ and $\theta = 1/60$, $A_{1/60}(3600) = \frac{60}{59} e^{1/60} \le \frac{3600}{3481} < 1.0342$;

- for $K_{\mathrm{sr}} = 30$ and $\theta = 1/5$, $A_{1/5}(30) = \frac{5}{4} e^{1/6} \le \frac{3}{2}$, so $\rho \ge 30 r_0 q$ yields $M_\rho(\cG) \ge \frac{2(-\ln(1 - \rho))}{3 q} \tau_q(\cG)$;

- for $K_{\mathrm{sr}} = 2$, $\theta = 1/2$, and $q = \rho / (2 r_0)$, we have $M_\rho(\cG) \ge \tau_{\rho / (2 r_0)}(\cG)$ for all $\rho \in (0, 1)$ and $r_0 \ge 1$.

**Proof.** 
If $\cG = \emptyset$, both sides vanish. Assume $\cG \neq \emptyset$ and fix $t \in (0, 1)$. For each $Y \in \cI(\cG)$, the family $\cK(Y) \coloneqq \Min\{E \setminus Y : E \in \cG\} \subseteq 2^V \setminus \{\emptyset\}$ covers $\cG$, so $\tau_q(\cG) \le \EE_{Y \sim \mu_t^{\cG}}[w_q(\cK(Y))]$. For each non-independent $Z \subseteq V$ ($Z \notin \cI(\cG)$), put $T_{\cG}(Z) \coloneqq \bigcap\{E \in \cG : E \subseteq Z\}$ and $m(Z) \coloneqq |T_{\cG}(Z)| \in \{0, \dots, r_0\}$.

We claim that $(Y, B) \mapsto (Y \sqcup B, B)$ is a bijection between
\[
  \Omega_1 \coloneqq \bigl\{(Y, B) : Y \in \cI(\cG),\; B \in \cK(Y)\bigr\}
  \quad\text{and}\quad
  \Omega_2 \coloneqq \bigl\{(Z, B) : Z \notin \cI(\cG),\; \emptyset \neq B \subseteq T_{\cG}(Z)\bigr\}
\]
with inverse $(Z, B) \mapsto (Z \setminus B, B)$. Indeed, if $(Y, B) \in \Omega_1$, then $B = E_0 \setminus Y$ for some $E_0 \in \cG$ gives $E_0 \subseteq Y \sqcup B =: Z \notin \cI(\cG)$, and every $E \in \cG$ with $E \subseteq Z$ satisfies $\emptyset \neq E \setminus Y \subseteq B$, forcing $E \setminus Y = B$ by minimality of $B$ and hence $B \subseteq T_{\cG}(Z)$. Conversely, if $(Z, B) \in \Omega_2$, then $Y \coloneqq Z \setminus B$ lies in $\cI(\cG)$ (any $E \subseteq Y$ would give $B \subseteq T_{\cG}(Z) \subseteq E \subseteq Z \setminus B$, contradicting $B \neq \emptyset$), and every $E \in \cG$ with $E \setminus Y \subseteq B$ has $E \subseteq Z$ and thus $B \subseteq T_{\cG}(Z) \subseteq E \setminus Y$, so $B \in \cK(Y)$.

Because $\{u\} \in \cK(Y)$ if and only if $u \in U_{\cG}(Y)$, summing $\lambda_t^{|Y|}$ over $|B| = 1$ and $\lambda_t^{|Y|} q^{|B|}$ over all $(Y, B) \in \Omega_1$ via $\Omega_2$ gives
\begin{gather*}
  Z_{\cG}(\lambda_t) B_t(\cG) = \sum_{Z \notin \cI(\cG)} m(Z) \lambda_t^{|Z| - 1}, \\
  Z_{\cG}(\lambda_t) \EE_{\mu_t^{\cG}}\bigl[w_q(\cK(Y))\bigr] = \sum_{Z \notin \cI(\cG)} \lambda_t^{|Z|} \Bigl[\bigl(1 + q / \lambda_t\bigr)^{m(Z)} - 1\Bigr].
\end{gather*}
For $x = q / \lambda_t > 0$ and $0 \le m \le r_0$, we have $(1 + x)^m - 1 = x \sum_{j = 0}^{m - 1} (1 + x)^j \le m x e^{(r_0 - 1) x}$, whence $\tau_q(\cG) \le e^{(r_0 - 1) q / \lambda_t} q B_t(\cG)$.

Applying the mean value theorem to $h_{\cG}$ on $[\theta u_2, u_2]$, where $u_2 = -\ln(1 - \rho) > 0$, via Lemma~(lem:hardcore)(2) yields $u_* \in (\theta u_2, u_2)$ and $t_* = 1 - e^{-u_*}$ with $B_{t_*}(\cG) \le \frac{M_\rho(\cG)}{(1 - \theta)(-\ln(1 - \rho))}$. Concavity of $\ln$ gives $(1 - \rho)^\theta \le 1 - \theta \rho$, so $\lambda_{t_*} > t_* > 1 - (1 - \rho)^\theta \ge \theta \rho \ge \theta K_{\mathrm{sr}} r_0 q$ and therefore $(r_0 - 1) q / \lambda_{t_*} \le \frac{r_0 - 1}{\theta K_{\mathrm{sr}} r_0} < \frac{1}{\theta K_{\mathrm{sr}}}$. Specializations~(1) and~(2) follow from $e^{1/60} \le 60/59$ and $e^{1/6} \le 6/5$, while~(3) uses $-\ln(1 - \rho) > \rho$ and $r_0 e^{-(1 - 1/r_0)} \ge 1$ for every $r_0 \ge 1$.

When $M_{\rho_0}(\cF)$ is tiny ($M_{\rho_0}(\cF) \le 1/50$), the additive error term $\sum_a e^{-k_a} q$ in our backward induction could swamp $q B_{\rho_0}(\cF)$. We handle that small-probability regime directly by a uniform-sprinkling argument in the spirit of Park and Pham~\cite{ParkPham2024}, allocating $19/20$ of the density to the final singleton round so that the leading constant approaches $1$.

**Lemma (Uniform-sprinkle small-probability bound).** 
Let $\cF \subseteq 2^V \setminus \{\emptyset\}$ be an $r$-bounded hypergraph on a finite set $V$ with $|V| = N \ge 2$ and $1 \le r \le N$. For every $q > 0$ and $\rho_0 \in (0, 2/3]$ with $L \coloneqq \rho_0 / q \ge 40{,}000 (\ln N)^2 \ln(e r)$,
\begin{equation}
  \tau_q(\cF) \le 1.20\,\frac{q}{-\ln(1 - \rho_0)}\bigl(e^{M_{\rho_0}(\cF)} - 1\bigr).
\end{equation}

**Proof.** 
Assume $\cF \neq \emptyset$. Set $\ell_0 \coloneqq r$, $\ell_i \coloneqq \lfloor \ell_{i - 1} / 2 \rfloor$ for $i \ge 1$, and $m \coloneqq \lfloor \log_2 r \rfloor + 1 \ge 1$, so that $\ell_{m - 1} = 1$ and $\ell_m = 0$. Define $\rho_m \coloneqq \frac{19}{20} \rho_0$, and when $m \ge 2$ set $\rho_1 = \dots = \rho_{m - 1} \coloneqq \frac{\rho_0}{20(m - 1)}$. Sample independent sets $W_i \sim V_{\rho_i}(V)$ ($1 \le i \le m$) and put $W_{\le i} \coloneqq \bigcup_{j = 1}^i W_j$ ($W_{\le 0} = \emptyset$). Since $1 - \prod_{i = 1}^m (1 - \rho_i) \le \sum_{i = 1}^m \rho_i \le \rho_0$, monotone coupling gives $\PP(W_{\le m} \in \cI(\cF)) \ge e^{-M_{\rho_0}(\cF)}$ and $\PP(W_{\le i} \notin \cI(\cF)) \le 1 - e^{-M_{\rho_0}(\cF)}$.

Fix a total order $\prec$ on $2^V$ and initialize $\cH_0 \coloneqq \cF$. In round $i = 1, \dots, m$, for each $S' \in \cH_{i - 1}$, choose $S'' \in \cH_{i - 1}$ minimizing $|H \setminus W_i|$ over $\{H \in \cH_{i - 1} : H \subseteq W_i \cup S'\}$ (breaking ties by $\prec$), set $T_i(S') \coloneqq S'' \setminus W_i \subseteq S'$, and place $\{T_i(S') : |T_i(S')| > \ell_i\}$ into $\cU_i$ and $\{T_i(S') : |T_i(S')| \le \ell_i\}$ into $\cH_i$. Inductively, every $H \in \cH_i$ satisfies $|H| \le \ell_i$ and $H \cup W_{\le i}$ contains some $E \in \cF$. On the event $\{W_{\le m} \in \cI(\cF)\}$, we have $\emptyset \notin \cH_m$ and $\ell_m = 0$, forcing $\cH_m = \emptyset$; hence $\bigcup_{i = 1}^m \cU_i \subseteq 2^V \setminus \{\emptyset\}$ covers $\cF$, and therefore
\[
  \tau_q(\cF)\,e^{-M_{\rho_0}(\cF)} \le \sum_{i = 1}^m \EE\bigl[w_q(\cU_i)\bigr].
\]

Fix $i \in [m]$ and condition on $W_{\le i - 1}$. If $\cH_{i - 1} = \emptyset$ or $W_i \notin \cI(\cH_{i - 1})$, then $\cU_i = \emptyset$. For any pair $(W_i, T)$ with $T \in \cU_i(W_i)$ and $|T| = t \in \{\ell_i + 1, \dots, \ell_{i - 1}\}$, put $Z \coloneqq W_i \sqcup T \notin \cI(\cH_{i - 1})$ (so $W_{\le i - 1} \cup Z \notin \cI(\cF)$) and let $S^*(Z) \in \cH_{i - 1}$ be the $\prec$-first edge contained in $Z$. Then $S^*(Z) \setminus W_i \subseteq T$, while minimality of $|T|$ forces $S^*(Z) \setminus W_i = T$, so $T \subseteq S^*(Z)$ ($|S^*(Z)| \le \ell_{i - 1}$) and $W_i = Z \setminus T$. Using $\PP(V_{\rho_i} = W_i) = \bigl(\frac{1 - \rho_i}{\rho_i}\bigr)^t \PP(V_{\rho_i} = Z)$ and summing over $(W_i, T)$ gives
\[
  \EE\bigl[w_q(\cU_i)\bigr] \le S_i\,\PP\bigl(W_{\le i} \notin \cI(\cF)\bigr) \le S_i\bigl(1 - e^{-M_{\rho_0}(\cF)}\bigr),
  \qquad
  S_i \coloneqq \sum_{t = \ell_i + 1}^{\ell_{i - 1}} \binom{\ell_{i - 1}}{t}\!\left(\frac{q(1 - \rho_i)}{\rho_i}\right)^t.
\]
Hence $\tau_q(\cF) \le \bigl(\sum_{i = 1}^m S_i\bigr)\bigl(e^{M_{\rho_0}(\cF)} - 1\bigr)$.

To evaluate the constant, recall that $-\ln(1 - \rho_0) \le \rho_0 / (1 - \rho_0)$ and $-\ln(1 - \rho_0) / \rho_0 \le \frac{3}{2} \ln 3$ for $\rho_0 \in (0, 2/3]$. At $i = m$ ($\ell_{m - 1} = 1$, $\ell_m = 0$, $\rho_m = \frac{19}{20} \rho_0$),
\[
  S_m\bigl(-\ln(1 - \rho_0)\bigr) = \frac{(1 - \rho_0) + \rho_0/20}{19\rho_0 / 20}\bigl(-\ln(1 - \rho_0)\bigr) q \le \frac{20 + \ln 3}{19} q < 1.1105\,q.
\]
If $m \ge 2$ (so $N \ge r \ge 2$), put $x \coloneqq q / \rho_i = 20(m - 1) / L$; since $m - 1 \le \ln N / \ln 2$, we have $x \le \frac{20}{40{,}000 (\ln 2)^2 \ln(2 e)} < 0.000615$. Because $\ell_{m - 2} \in \{2, 3\}$, we get $S_{m - 1} \le 3 x^2 + x^3$; for $1 \le i \le m - 2$, the inequalities $\ell_1 > \dots > \ell_{m - 2} \ge 2$ and $\ell_{i - 1} \le 2\ell_i + 1$ yield $S_i \le x (4 x)^{\ell_i}$, so $\sum_{i = 1}^{m - 2} S_i \le \frac{16 x^3}{1 - 4 x} < 32 x^3$. Consequently $\sum_{i = 1}^{m - 1} S_i < 4 x^2 = \frac{1600 (m - 1)^2}{L} \frac{q}{\rho_0}$, and multiplying by $-\ln(1 - \rho_0)$ gives
\[
  \left(\sum_{i = 1}^{m - 1} S_i\right)\bigl(-\ln(1 - \rho_0)\bigr) \le \frac{3 \ln 3}{50 (\ln 2)^2 \ln(2 e)}\,q < 0.0811\,q.
\]
Adding the two pieces yields $(1.1105 + 0.0811) q < 1.20 q$.

To descend from large edge sizes down to the base scale of Lemma~(lem:small-edge), we randomly peel a $\gamma$-fraction of an independent set $Y \sim \mu_\rho^{\cH}$. Crucially, conditioning on the peeled subset $A = Y \cap \xi$ preserves the hard-core law at a slightly reduced density $\rho'$ while increasing the entropy defect $\widetilde{D}$ by at most $\frac{\gamma}{1 - \gamma} B_\rho(\cH)$.

**Lemma ($\gamma$-thinning coupling and thinning-KL drift).** 
Let $\cH \subseteq 2^V \setminus \{\emptyset\}$ be an antichain on a finite set $V$, let $\rho, \gamma \in (0, 1)$, and set $\rho' \coloneqq \frac{(1 - \gamma)\rho}{1 - \gamma\rho} \in (0, \rho)$. Couple $Y \sim \mu_\rho^{\cH}$ with $A \coloneqq Y \cap \xi$ for $\xi \sim V_\gamma(V)$ independent of $Y$, write $\nu_\gamma$ for the law of $A$, and for each $A \in \cI(\cH)$ define $S_{\cH}(A) \coloneqq U_{\cH}(A)$, $V_A \coloneqq V \setminus (A \sqcup S_{\cH}(A))$, and $\cH_A \coloneqq \{F \in \Min\{E \setminus A : E \in \cH\} : |F| \ge 2\}$. Then:

- $\cH_A \subseteq 2^{V_A} \setminus \{\emptyset\}$ is an antichain, $(Y \setminus A \mid A) \sim \mu_{\rho'}^{\cH_A}$ on $V_A$, $U_{\cH}(Y) = S_{\cH}(A) \sqcup U_{\cH_A}(Y \setminus A)$ pathwise, and $B_\rho(\cH) = \EE_{A \sim \nu_\gamma}\bigl[|S_{\cH}(A)| + B_{\rho'}(\cH_A)\bigr]$;

- $\EE_{A \sim \nu_\gamma}\bigl[\widetilde{D}(\cH_A, \rho')\bigr] \le \widetilde{D}(\cH, \rho) + \frac{\gamma}{1 - \gamma} B_\rho(\cH)$.

**Proof.** 
For (1), fix $A \in \cI(\cH)$. Because $\emptyset \notin \Min\{E \setminus A : E \in \cH\}$ and its singleton members are precisely $\{\{u\} : u \in S_{\cH}(A)\}$, every minimal set $F$ of size at least $2$ is disjoint from $S_{\cH}(A)$ and hence lies in $V_A$. For $R \subseteq V \setminus A$, we have $A \sqcup R \in \cI(\cH)$ if and only if $R \subseteq V_A$ and $R \in \cI(\cH_A)$, with joint weight $Z_{\cH}(\lambda_\rho)^{-1} (\gamma \lambda_\rho)^{|A|} ((1 - \gamma)\lambda_\rho)^{|R|}$. Since $(1 - \gamma)\lambda_\rho = \lambda_{\rho'}$, the conditional law of $Y \setminus A$ given $A$ is $\mu_{\rho'}^{\cH_A}$, and $U_{\cH}(A \sqcup R) = S_{\cH}(A) \sqcup U_{\cH_A}(R)$ holds for every such pair, proving (1).

For (2), summing the joint weight over $R \in \cI(\cH_A)$ and using $1 - \rho = (1 - \gamma \rho)(1 - \rho')$ gives
\[
  \nu_\gamma(A) = \PP(V_{\gamma\rho} = A)\,\exp\Bigl(M_\rho(\cH) - M_{\rho'}(\cH_A) + \ln(1 - \rho') |S_{\cH}(A)|\Bigr),
\]
so taking $\EE_{\nu_\gamma}[\ln(\nu_\gamma(A) / \PP(V_{\gamma\rho} = A))]$ yields
\begin{equation}
  M_\rho(\cH) = \KL\bigl(\nu_\gamma \,\|\, V_{\gamma\rho}\bigr) + \EE_{\nu_\gamma}\bigl[M_{\rho'}(\cH_A)\bigr] - \ln(1 - \rho')\,\EE_{\nu_\gamma}\bigl[|S_{\cH}(A)|\bigr].
\end{equation}
Enumerating $V = \{v_1, \dots, v_m\}$, Lemma~(lem:hardcore)(1) and conditioning on $(Y_{<j}, A_{<j})$ give $\PP(v_j \in A \mid Y_{<j}, A_{<j}) = \gamma \PP_{\mu_\rho^{\cH}}(v_j \in Y \mid Y_{<j}) \in [0, \gamma\rho]$, so $\PP_{\nu_\gamma}(v_j \in A \mid A_{<j}) \in [0, \gamma\rho]$ with mean $\gamma p_{\{v_j\}}^{\cH, \rho}$. As in Lemma~(lem:hardcore)(3), convexity of $\dkl(\cdot \| \gamma\rho)$ on $[0, \gamma\rho]$ gives $\KL(\nu_\gamma \| V_{\gamma\rho}) \le (-\ln(1 - \gamma\rho)) B_\rho(\cH)$. Dividing~(eq:thin-kl) by $-\ln(1 - \rho') \in (0, -\ln(1 - \rho))$, applying part~(1), and noting that
\[
  \frac{-\ln(1 - \gamma\rho)}{-\ln(1 - \rho')} \le \frac{\gamma\rho / (1 - \gamma\rho)}{(1 - \gamma)\rho / (1 - \gamma\rho)} = \frac{\gamma}{1 - \gamma}
\]
produces part~(2).

### Unified cliff switching, outer-tree drift, and backward induction

After a $\gamma$-thinning step $A \sim \nu_\gamma$, we want to eliminate every active edge $F \in \cH_A$ whose size still exceeds the next rank threshold $k_{i + 1}$. Because every full top edge $F \in \cH_A$ automatically satisfies $p_F^{\cH_A, \rho'} = 0 < (c\rho')^{|F|}$ while all its proper subsets lie in $\cI(\cH_A)$, dropping the independence restriction merges full top edges and proper cliff subsets into a single unified cliff family controlled by one conditional blocking inequality.

Throughout this subsection we maintain two antichains $\cG_{\mathrm{rem}} \subseteq \cH$: the ambient hypergraph $\cH$ retains all hard-core constraints (including parked lower-rank edges and outer-tree branching constraints) so that the potential $\widetilde{\Psi}(\cH)$ telescopes across stages, whereas $\cG_{\mathrm{rem}}$ tracks only the still-uncovered active edges of rank at most $k_i$. Fix a finite ordered set $(V, <)$ with $|V| \le N$, antichains $\cG_{\mathrm{rem}} \subseteq \cH \subseteq 2^V \setminus \{\emptyset\}$ with $\rank(\cG_{\mathrm{rem}}) \le k_i$, integers $1 \le k_{i + 1} < k_i$, parameters $\rho, \gamma, c \in (0, 1)$, $\rho' = \frac{(1 - \gamma)\rho}{1 - \gamma\rho}$, and $q = \rho / L > 0$. For $A \in \cI(\cH)$, define
\begin{align*}
  \cG_{\mathrm{rem}, A}^* &\coloneqq \Min\bigl\{E \setminus A : E \in \cG_{\mathrm{rem}},\; (E \setminus A) \cap S_{\cH}(A) = \emptyset\bigr\}, \\
  \cK_A^* &\coloneqq \bigl\{F \in \cH_A : \text{there exists } G \in \cG_{\mathrm{rem}, A}^* \text{ with } F \subseteq G\bigr\}, \\
  \cF_{\mathrm{top}}(A) &\coloneqq \bigl\{F \in \cK_A^* : |F| > k_{i + 1}\bigr\},
\end{align*}
and the *unified cliff family*
\begin{multline*}
  \cC_{\mathrm{cliff}}(A) \coloneqq \Bigl\{I \subseteq V_A : |I| > k_{i + 1},\; \text{there is } F \in \cF_{\mathrm{top}}(A) \text{ with } I \subseteq F, \\
  p_I^{\cH_A, \rho'} < (c\rho')^{|I|},\; \text{and some } v \in I \text{ has } p_{I \setminus \{v\}}^{\cH_A, \rho'} \ge (c\rho')^{|I| - 1}\Bigr\}.
\end{multline*}
Because $\cH_A$ is an antichain, every $I \subseteq F \in \cF_{\mathrm{top}}(A)$ satisfies $k_{i + 1} + 1 \le |I| \le k_i$ and $I \setminus \{v\} \in \cI(\cH_A)$ for every $v \in I$.

**Lemma (Unified cliff switching).** 
Under the standing setup above, for every integer $0 \le j \le k_i - k_{i + 1} - 1$, letting $\cC_{\mathrm{cliff}}^{(k_i - j)}(A) \coloneqq \{I \in \cC_{\mathrm{cliff}}(A) : |I| = k_i - j\}$, we have
\begin{equation}
  \EE_{A \sim \nu_\gamma}\!\Bigl[w_q\bigl(\cC_{\mathrm{cliff}}^{(k_i - j)}(A)\bigr)\Bigr]
  \le \frac{1}{1 - c}\binom{|V|}{\le j}\!\left(\frac{1 - \gamma\rho}{c \gamma L}\right)^{k_i - j - 1} q\,B_\rho(\cH).
\end{equation}

**Proof.** 
Fix $m \coloneqq k_i - j \in \{k_{i + 1} + 1, \dots, k_i\}$. For each pair $(A, I)$ with $A \in \cI(\cH)$ and $I \in \cC_{\mathrm{cliff}}^{(m)}(A)$, pick lexicographically first $F \in \cF_{\mathrm{top}}(A)$ with $I \subseteq F$, $G \in \cG_{\mathrm{rem}, A}^*$ with $F \subseteq G$, and $E' \in \cG_{\mathrm{rem}}$ with $E' \setminus A = G$. Set $Z_I \coloneqq A \sqcup I$ and $T_{\mathrm{diff}} \coloneqq E' \setminus I$, so $E' = I \sqcup T_{\mathrm{diff}}$ and $|T_{\mathrm{diff}}| = |E'| - m \le j$.

We first verify that $(A, I) \mapsto (Z_I, T_{\mathrm{diff}})$ is injective. Suppose $(A_1, I_1)$ and $(A_2, I_2)$ yield the same $(Z_I, T_{\mathrm{diff}})$ via $E'_1, E'_2 \in \cG_{\mathrm{rem}}$. Then $I_2 \setminus A_1 \subseteq (A_2 \sqcup I_2) \setminus A_1 = I_1$, so
\[
  E'_2 \setminus A_1 = (I_2 \setminus A_1) \cup (T_{\mathrm{diff}} \setminus A_1) \subseteq I_1 \cup (T_{\mathrm{diff}} \setminus A_1) = E'_1 \setminus A_1 \in \cG_{\mathrm{rem}, A_1}^*.
\]
In particular $(E'_2 \setminus A_1) \cap S_{\cH}(A_1) = \emptyset$, so minimality in $\cG_{\mathrm{rem}, A_1}^*$ forces $E'_2 \setminus A_1 = E'_1 \setminus A_1$. Because $I_1 \subseteq E'_1 \setminus A_1$ and $I_1 \cap T_{\mathrm{diff}} = \emptyset$, this implies $I_1 \subseteq I_2 \setminus A_1 \subseteq I_2$. By symmetry $I_1 = I_2$, and hence $A_1 = Z_I \setminus I_1 = A_2$.

Next we transfer probability mass from $A$ to $A^* \coloneqq A \sqcup J$, where $v \in I$ is the $<$-least vertex with $p_J^{\cH_A, \rho'} \ge (c\rho')^{m - 1}$ for $J \coloneqq I \setminus \{v\} \in \cI(\cH_A)$. Note that $A^* \in \cI(\cH)$. Conditioning $R \sim \mu_{\rho'}^{\cH_A}$ on $\{J \subseteq R\}$ induces $\mu_{\rho'}^{\cH'}$ on $V_A \setminus J$ for $\cH' = \Min\{E \setminus J : E \in \cH_A\} \subseteq 2^{V_A \setminus J} \setminus \{\emptyset\}$, with $p_{\{v\}}^{\cH', \rho'} = p_I^{\cH_A, \rho'} / p_J^{\cH_A, \rho'}$ and $\{v \in U_{\cH'}(R \setminus J)\} = \{v \in U_{\cH_A}(R)\}$. Applying Lemma~(lem:hardcore)(1) to $(\cH', v)$---valid both when $I \in \cI(\cH_A)$ and when $I = F \in \cH_A$, where $\{v\} \in \cH'$ and $p_I^{\cH_A, \rho'} = 0$---gives
\begin{equation}
  \PP_{R \sim \mu_{\rho'}^{\cH_A}}\bigl(v \in U_{\cH_A}(R) \mid J \subseteq R\bigr) = 1 - \frac{p_I^{\cH_A, \rho'}}{\rho'\,p_J^{\cH_A, \rho'}} > 1 - c,
\end{equation}
and therefore~(eq:cond-block) implies $\PP_{R \sim \mu_{\rho'}^{\cH_A}}(J \subseteq R,\, v \in U_{\cH_A}(R)) > (1 - c)(c\rho')^{m - 1}$. Under the coupling $(Y, A_{\mathrm{draw}})$ from Lemma~(lem:thinning)(1), the assignment $R \mapsto Y^* = A \sqcup R$ gives a bijection
\[
  \bigl\{R \in \cI(\cH_A) : J \subseteq R,\; v \in U_{\cH_A}(R)\bigr\}
  \;\xrightarrow{\;\sim\;}\;
  \bigl\{Y^* \in \cI(\cH) : A^* \subseteq Y^*,\; v \in U_{\cH}(Y^*)\bigr\}
\]
with probability ratio
\[
  \PP(Y = Y^*,\; A_{\mathrm{draw}} = A) = \left(\frac{1 - \gamma}{\gamma}\right)^{m - 1} \PP(Y = Y^*,\; A_{\mathrm{draw}} = A^*).
\]
Substituting $\frac{q}{\rho'} \frac{1 - \gamma}{\gamma} = \frac{1 - \gamma\rho}{\gamma L}$ yields
\[
  \nu_\gamma(A)\,q^m < \frac{1}{1 - c}\!\left(\frac{1 - \gamma\rho}{c \gamma L}\right)^{m - 1} q \sum_{\substack{Y^* \in \cI(\cH) \\ A^* \subseteq Y^*,\; v \in U_{\cH}(Y^*)}} \PP(Y = Y^*,\; A_{\mathrm{draw}} = A^*).
\]
Since $A^* \sqcup \{v\} = Z_I$, the map $(A, I) \mapsto (A^*, v, T_{\mathrm{diff}})$ is injective. Summing over all $T_{\mathrm{diff}} \subseteq V$ of size at most $j$, all $Y^* \in \cI(\cH)$, all $v \in U_{\cH}(Y^*)$, and all $A^* \subseteq Y^*$ gives
\[
  \sum_{Y^*, v, A^*} \PP(Y = Y^*,\; A_{\mathrm{draw}} = A^*) = \EE_{\mu_\rho^{\cH}}\bigl[|U_{\cH}(Y)|\bigr] = B_\rho(\cH),
\]
proving the lemma.

**Lemma (Uniform $c$-badness of surviving top edges).** 
Under the standing setup above, define $\cF_{\mathrm{surv}}^*(A) \coloneqq \{F \in \cF_{\mathrm{top}}(A) : \text{no } I \in \cC_{\mathrm{cliff}}(A) \text{ satisfies } I \subseteq F\}$. For every $F \in \cF_{\mathrm{surv}}^*(A)$ and every proper subset $J \subsetneq F$ with $|J| \ge k_{i + 1}$, we have $J \in \cI(\cH_A)$ and $p_J^{\cH_A, \rho'} < (c\rho')^{|J|}$.

**Proof.** 
Since $\cH_A$ is an antichain, $J \in \cI(\cH_A)$. If $p_J^{\cH_A, \rho'} \ge (c\rho')^{|J|}$, enumerate $F \setminus J = \{v_1, \dots, v_d\}$ ($d \ge 1$) and put $K_t \coloneqq J \sqcup \{v_1, \dots, v_t\}$ for $0 \le t \le d$. Because $p_{K_0}^{\cH_A, \rho'} \ge (c\rho')^{|K_0|}$ while $K_d = F \in \cH_A$ satisfies $p_{K_d}^{\cH_A, \rho'} = 0 < (c\rho')^{|K_d|}$, the least $t^* \in [d]$ with $p_{K_{t^*}}^{\cH_A, \rho'} < (c\rho')^{|K_{t^*}|}$ gives $K_{t^*} \in \cC_{\mathrm{cliff}}(A)$ with $K_{t^*} \subseteq F$, contradicting $F \in \cF_{\mathrm{surv}}^*(A)$.

To crush the survival probability of every $F \in \cF_{\mathrm{surv}}^*(A)$ without losing potential, we run a finite two-rule decision tree that peels away singletons and branches on any nonempty independent set whose marginal falls below $(\beta \rho')^{|I|}$ ($0 < c < \beta < 1/e$). At every leaf $\ell$, every nonempty independent set $I' \in \cI(\cH_\ell)$ satisfies the lower marginal bound $p_{I'}^{\cH_\ell, \rho'} \ge (\beta \rho')^{|I'|}$, forcing every $c$-bad subset $J$ to survive with probability less than $(c/\beta)^{|J|}$.

**Lemma (Two-rule outer-tree drift and survival contraction).** 
Let $\cH_0 \subseteq 2^{V_0'} \setminus \{\emptyset\}$ be an antichain on a finite set $V_0'$, and fix $\rho' \in (0, 1)$ and $0 < c < \beta < 1/e$. Form a rooted decision tree $\cT$ starting from $(V_0', \cH_0, C = \emptyset, D = \emptyset)$ by repeatedly applying the first applicable rule to a node $(V, \cH, C, D)$:

- If $S \coloneqq \{v \in V : \{v\} \in \cH\} \neq \emptyset$, step deterministically to $(V \setminus S,\, \{E \in \cH : E \cap S = \emptyset\},\, C,\, D \sqcup S)$.

- Otherwise, if some $I \in \cI(\cH) \setminus \{\emptyset\}$ satisfies $p_I \coloneqq p_I^{\cH, \rho'} < (\beta\rho')^{|I|}$, branch to $(V \setminus I,\, \Min\{E \setminus I : E \in \cH\},\, C \sqcup I,\, D)$ with probability $p_I$ and to $(V,\, \Min(\cH \cup \{I\}),\, C,\, D)$ with probability $1 - p_I$.

Let $\cL$ be the leaves of $\cT$, with reach probabilities $\pi_\ell > 0$ and states $(V_\ell, \cH_\ell, C_\ell, D_\ell)$. Then:

- for every $d > 0$, $\alpha \in [1, 1 + d]$, $\lambda_D \coloneqq \frac{1 + d}{\ln(1/\beta) - 1} > 0$, $\Psi(\cH) \coloneqq \alpha B_{\rho'}(\cH) + \lambda_D \widetilde{D}(\cH, \rho')$, and $q > 0$, we have $\EE_{\ell \sim \pi}[q |D_\ell|] \le q\bigl(\Psi(\cH_0) - \EE_{\ell \sim \pi}[\Psi(\cH_\ell)]\bigr)$;

- for every $J \in \cI(\cH_0) \setminus \{\emptyset\}$ with $p_J^{\cH_0, \rho'} < (c\rho')^{|J|}$, the sum of $\pi_\ell$ over all $\ell \in \cL$ with $J \cap D_\ell = \emptyset$ and $J \setminus C_\ell \in \cI(\cH_\ell)$ is strictly less than $(c/\beta)^{|J|}$;

- when $\cH_0 = \cH_A$ on $V_A$ and $F \in \cF_{\mathrm{surv}}^*(A)$, the total probability of leaves $\ell \in \cL$ with $F \cap D_\ell = \emptyset$ and $\min\{|F'| : F' \in \cH_\ell,\, F' \subseteq F \setminus C_\ell\} > k_{i + 1}$ is strictly less than $\binom{k_i}{\le k_i - k_{i + 1}} (c/\beta)^{k_{i + 1}}$.

**Proof.** 
Each step preserves antichainness and $\emptyset \notin \cH$ while strictly decreasing $(|V|, |\cI(\cH)|)$ lexicographically, so $\cT$ is finite. Moreover, the leaf events $E_\ell \coloneqq \{C_\ell \sqcup R'' : R'' \in \cI(\cH_\ell)\}$ partition $\cI(\cH_0)$ with $\pi_\ell = \mu_{\rho'}^{\cH_0}(E_\ell)$ and $(R \setminus C_\ell \mid E_\ell) \sim \mu_{\rho'}^{\cH_\ell}$, and every leaf satisfies $p_{I'}^{\cH_\ell, \rho'} \ge (\beta\rho')^{|I'|}$ for all $I' \in \cI(\cH_\ell)$.

For (1), inspect one step from $(V, \cH)$. Under~(R1), removing $S$ yields $\Delta B = -|S|$, $\Delta M = \ln(1 - \rho') |S|$, and $\Delta \widetilde{D} = 0$, so $q |S| \le \alpha q |S| = q(-\Delta \Psi)$. Under~(R2), let $\cH_1$ and $\cH_2$ denote the two children. Because $\EE[|R|]$ decomposes as $p_I(|I| + \EE_{\mu_{\rho'}^{\cH_1}}[|R_1|]) + (1 - p_I)\EE_{\mu_{\rho'}^{\cH_2}}[|R_2|]$ while $|V|$ drops by $|I|$ on the first branch, Lemma~(lem:hardcore)(1) gives $\Delta B = p_I |I| \frac{1 - \rho'}{\rho'} > 0$. Meanwhile, comparing partition functions gives $e^{-M_{\rho'}(\cH_1)} = e^{-M_{\rho'}(\cH)} p_I / (\rho')^{|I|}$ and $e^{-M_{\rho'}(\cH_2)} = e^{-M_{\rho'}(\cH)} (1 - p_I)$, so
\[
  \Delta M = p_I \ln\frac{(\rho')^{|I|}}{p_I} - (1 - p_I)\ln(1 - p_I) > p_I |I| \ln(1/\beta).
\]
Using $-\ln(1 - \rho') \le \rho' / (1 - \rho')$, we obtain $\Delta \widetilde{D} = \Delta B - \frac{\Delta M}{-\ln(1 - \rho')} < -(\ln(1/\beta) - 1)\Delta B$, whence $\Delta \Psi < (\alpha - (1 + d))\Delta B \le 0$. Summing down $\cT$ yields~(1).

For (2), every leaf $\ell$ with $J \cap D_\ell = \emptyset$ and $J \setminus C_\ell \in \cI(\cH_\ell)$ satisfies $p_{J \setminus C_\ell}^{\cH_\ell, \rho'} \ge (\beta\rho')^{|J \setminus C_\ell|} \ge (\beta\rho')^{|J|}$. Summing $\pi_\ell p_{J \setminus C_\ell}^{\cH_\ell, \rho'} = \PP_{\mu_{\rho'}^{\cH_0}}(R \in E_\ell,\, J \subseteq R)$ over all such leaves gives $(\beta\rho')^{|J|} \sum \pi_\ell \le p_J^{\cH_0, \rho'} < (c\rho')^{|J|}$.

For (3), if $F \cap D_\ell = \emptyset$ then $F \setminus C_\ell \notin \cI(\cH_\ell)$ contains some $F' \in \cH_\ell$. If $|F'| \ge k_{i + 1} + 1$, pick $u_\ell \in F'$ and put $J_\ell \coloneqq (F' \setminus \{u_\ell\}) \sqcup (F \cap C_\ell) \subsetneq F$. Then $|J_\ell| \ge k_{i + 1}$ (so $J_\ell$ is $c$-bad by Lemma~(lem:c-bad)), $J_\ell \cap D_\ell = \emptyset$, and $J_\ell \setminus C_\ell = F' \setminus \{u_\ell\} \in \cI(\cH_\ell)$. Taking a union bound in~(2) over the at most $\binom{k_i}{\le k_i - k_{i + 1}}$ proper subsets $J \subsetneq F$ of size at least $k_{i + 1}$ gives~(3).

We now assemble the multi-sub-step backward induction. Two independent parameter balances determine the $(\ln N)^2 \ln(e r)$ threshold of Theorem~(thm:cover-prob). At the threshold $L \asymp (\ln N)^2 \ln(e r)$, we have $c \gamma L = \Theta(1)$, so keeping the cliff-switching factor $\binom{|V|}{\le j} (c \gamma L)^{-(k_i - j - 1)}$ in Lemma~(lem:cliff) exponentially small requires shrinking the rank slowly by $j = k_i - k_{i + 1} \asymp k_i / \ln N$, which yields $s \asymp (\ln N) \ln r$ rank stages. Independently, because $c/\beta = e^{-2}$ is constant, contracting surviving active edges against the at most $N^{k_i}$ choices requires $T_{\mathrm{sub}} = \lceil \ln N \rceil$ sub-steps per stage; multiplying the two gives $T_{\mathrm{tot}} = s T_{\mathrm{sub}} \asymp (\ln N)^2 \ln(e r)$ total thinning steps, which in turn fixes the $(\ln N)^2 \ln(e r)$ ratio. Under $(\beta, c) = (e^{-5}, e^{-7})$, the constant $C_0 = 4 \times 10^5$ is close to sharp (at $C_0 = 3.5 \times 10^5$, the switching exponent turns positive).

**Proposition (Multi-sub-step backward induction).** 
Fix $\beta \coloneqq e^{-5}$, $c \coloneqq e^{-7}$, $d \coloneqq \frac{1}{25}$, $\lambda_D \coloneqq \frac{13}{50}$, and $M_* \coloneqq A_{1/60}(3600) \le \frac{3600}{3481} < 1.0342$. Let $N \ge 3000$, $1 \le r \le N$, $\rho_0 \in (0, 1)$, and $q > 0$ satisfy $L \coloneqq \rho_0 / q \ge 40{,}000 (\ln N)^2 \ln(e r)$ and $r > \frac{7}{28{,}800} L$. Define $k_0 \coloneqq r$ and $k_{i + 1} \coloneqq \lfloor (1 - \frac{1}{\ln N}) k_i \rfloor$, stopping at the first $s \ge 1$ with $k_s \le \frac{7}{28{,}800} L$, and set
\begin{gather*}
  T_{\mathrm{sub}} \coloneqq \lceil \ln N \rceil, \qquad
  T_{\mathrm{tot}} \coloneqq s T_{\mathrm{sub}}, \qquad
  \gamma \coloneqq \frac{1}{8 T_{\mathrm{tot}}}, \\
  \rho_{t + 1} \coloneqq \frac{(1 - \gamma)\rho_t}{1 - \gamma\rho_t}, \qquad
  \alpha_t \coloneqq 1 + \frac{T_{\mathrm{tot}} - t}{25 T_{\mathrm{tot}}}, \qquad
  \widetilde{\Psi}_t(\cH) \coloneqq \alpha_t B_{\rho_t}(\cH) + \lambda_D \widetilde{D}(\cH, \rho_t).
\end{gather*}
Then for every $i \in \{s, \dots, 0\}$, every finite set $V$ with $|V| \le N$, and every pair of antichains $\cG \subseteq \cH \subseteq 2^V \setminus \{\emptyset\}$ with $\rank(\cG) \le k_i$,
\begin{equation}
  \tau_q(\cG) \le M_* q\,\widetilde{\Psi}_{i T_{\mathrm{sub}}}(\cH) + \sum_{a = i}^{s - 1} e^{-k_a} q.
\end{equation}

**Proof.** 
We first record the parameter bounds for $N \ge 3000$ ($\ln N > 8.0063$). For every $0 \le i < s$, we have $k_i > \frac{7}{28{,}800} L \ge \frac{175}{18} (\ln N)^2 \ln(e r) > 623.2$, so $k_i \ge 624$, $k_{i + 1} \ge 546$, and $\Delta_i \coloneqq k_i - k_{i + 1} = \lceil k_i / \ln N \rceil \ge 1$. From $623 < k_{s - 1} \le r (1 - 1/\ln N)^{s - 1} \le r e^{-(s - 1)/\ln N}$ (valid with equality at $s = 1$) and $(\ln N)\ln 623 > 51 > 1$, it follows that $s < (\ln N) \ln r < (\ln N) \ln(e r)$. Since $T_{\mathrm{sub}} < (1 + \frac{1}{\ln 3000}) \ln N < \frac{9}{8} \ln N$, we have $9 \le T_{\mathrm{tot}} < \frac{9}{8} (\ln N)^2 \ln(e r) < k_i$, $\frac{\gamma}{1 - \gamma} = \frac{1}{8 T_{\mathrm{tot}} - 1} \le \frac{9}{71 T_{\mathrm{tot}}}$, $\rho_t \ge (1 - \gamma)^t \rho_0 \ge \frac{7}{8} \rho_0$, and $q < 10^{-6} < 1$.

In the base case $i = s$, we have $\rho_{T_{\mathrm{tot}}} \ge \frac{7}{8}\rho_0 \ge 3600 k_s q$, so Lemmas~(lem:small-edge)(1) (via~(eq:small-edge)) and~(lem:hardcore)(3) yield $\tau_q(\cG) \le M_* q B_{\rho_{T_{\mathrm{tot}}}}(\cH) \le M_* q \widetilde{\Psi}_{T_{\mathrm{tot}}}(\cH)$.

For the inductive step $i + 1 \to i$, split $\cG = \cG_0^{\mathrm{act}} \sqcup \cG_0^{\mathrm{park}}$ into edges of size greater than $k_{i + 1}$ and at most $k_{i + 1}$, initialize $(V_0', \cH_0) \coloneqq (V, \cH)$, and run $m = 1, \dots, T_{\mathrm{sub}}$ sub-steps (with $t = i T_{\mathrm{sub}} + m - 1$).

In sub-step $m$, we first draw $A_m \sim \nu_\gamma(\cH_{m - 1}, \rho_t)$, add $\cC_m^{\mathrm{thin}} \coloneqq \{\{u\} : u \in S_{\cH_{m - 1}}(A_m)\} \cup \cC_{\mathrm{cliff}}(A_m)$ to our random cover $\cC_{\mathrm{tot}}$, park every remaining active edge whose lexicographically first subset in $\cK_{A_m}^*$ has size at most $k_{i + 1}$, and pass the rest to $\cF_{\mathrm{surv}}^*(A_m)$.

We then run the tree $\cT_m$ of Lemma~(lem:outer-tree) on $(V_{A_m}, \cH_{A_m})$ at density $\rho_{t + 1}$ to reach a leaf $\ell_m$, add $\{\{u\} : u \in D_{\ell_m}\}$ to $\cC_{\mathrm{tot}}$, park surviving active edges that drop to size at most $k_{i + 1}$ in $\cH_{\ell_m}$, and carry the remaining active edges into sub-step $m + 1$.

To control the cover cost per sub-step, observe that $R_t \coloneqq \frac{c \gamma (\rho_t / q)}{1 - \gamma\rho_t} > \frac{7}{8} c \gamma L > \frac{35{,}000}{9} e^{-7} > 3.546 > e^{1.265}$. For $0 \le j \le \Delta_i - 1$, we have $\binom{|V_{m - 1}'|}{\le j} \le \binom{N}{\le \Delta_i} < 2 e^{k_i}$ and $k_i - j - 1 \ge k_{i + 1} > 0.873 k_i$, so $\frac{1}{1 - e^{-7}} < \frac{3}{2}$ and~(eq:cliff-bound) in Lemma~(lem:cliff) give
\[
  \EE_{A_m}\bigl[w_q(\cC_{\mathrm{cliff}}(A_m))\bigr] < 3 k_i e^{-0.1 k_i} q B_{\rho_t}(\cH_{m - 1}) < \frac{1}{142 T_{\mathrm{tot}}} q B_{\rho_t}(\cH_{m - 1}).
\]
Since $\alpha_t - \alpha_{t + 1} = \frac{1}{25 T_{\mathrm{tot}}}$ and $\frac{1}{25} - \frac{13}{50}\cdot \frac{9}{71} = \frac{1}{142}$, combining Lemma~(lem:thinning)(1)--(2) with Lemma~(lem:outer-tree)(1) (noting $\alpha_{t + 1} \ge 1$) telescopes across $m = 1, \dots, T_{\mathrm{sub}}$ to
\[
  \EE\bigl[w_q(\cC_{\mathrm{tot}})\bigr] \le M_* q\,\Bigl(\widetilde{\Psi}_{i T_{\mathrm{sub}}}(\cH) - \EE\bigl[\widetilde{\Psi}_{(i + 1) T_{\mathrm{sub}}}(\cH_{T_{\mathrm{sub}}})\bigr]\Bigr).
\]
Finally, the induction hypothesis at $i + 1$ bounds $\EE[\tau_q(\cG_{T_{\mathrm{sub}}}^{\mathrm{park}})]$, while $u \coloneqq \Delta_i / k_i < 0.13$ and Lemma~(lem:outer-tree)(3) bound the per-sub-step survival probability of each edge $E \in \cG_0^{\mathrm{act}}$ by
\[
  \binom{k_i}{\le \Delta_i} e^{-2 k_{i + 1}} < e^{(h_2(0.13) - 2 \cdot 0.873) k_i} < e^{-1.35 k_i},
\]
where $h_2$ is the binary entropy function in nats. Across $T_{\mathrm{sub}} \ge \ln N$ sub-steps ($0.35 \ln 3000 > 1$), multiplying by $|\cG_0^{\mathrm{act}}| \le N^{k_i}$ and $q^{|E|} \le q$ yields $\EE[w_q(\cG_{T_{\mathrm{sub}}}^{\mathrm{act}})] \le N^{k_i} (e N)^{-k_i} q = e^{-k_i} q$, closing the induction.

**Proof (Proof of Theorem~(thm:cover-prob)).** 
Pass first to the antichain $\cF_0 \coloneqq \Min(\cF)$ and put $V_1 \coloneqq V_{\mathrm{act}}(\cF_0) = \bigcup_{E \in \cF_0} E$. This leaves $\cI(\cF)$, $M_p(\cF)$, and $\tau_q(\cF)$ unchanged, keeps $\cF_0$ an $r$-bounded family, and gives $N_0 \coloneqq \max(2, |V_1|) \le N$. If $|V_1| = 0$, both sides vanish. If $|V_1| = 1$, then $\cF_0 = \{\{v_0\}\}$, $M_p = -\ln(1 - p)$, and $\tau_q \le q$, giving the bound with factor $2/3 < 1$.

Assume now that $N_0 = |V_{\mathrm{act}}(\cF_0)| \ge 2$, restrict the ground set to $V_{\mathrm{act}}(\cF_0)$, and set $r_{\mathrm{eff}} \coloneqq \min(r, N_0) \in [1, N_0]$. If $p \ge 30 r q \ge 30 r_{\mathrm{eff}} q$, Lemma~(lem:small-edge)(2) finishes immediately. Otherwise~(eq:cover-prob-hyp) gives $p \ge C_0 (\ln N_0)^2 \ln(e r_{\mathrm{eff}}) q$. Put $p_0 \coloneqq \min(p, 2/3)$ and $u_0 \coloneqq -\ln(1 - p_0) > 0$. By Lemma~(lem:hardcore)(2)--(3) and the mean value theorem for $h_{\cF_0}$ on $[\frac{1}{10} u_0, u_0]$, there exists $\rho_0 \in \bigl(1 - (1 - p_0)^{1/10},\, p_0\bigr) \subseteq (0, 2/3)$ such that
\begin{equation}
  B_{\rho_0}(\cF_0) \le \frac{10}{9}\,\frac{M_{p_0}(\cF_0)}{-\ln(1 - p_0)} \le \frac{10}{9}\,\frac{M_p(\cF_0)}{-\ln(1 - p)}.
\end{equation}
Moreover, $\rho_0 > p/10$ (using $(1 - p)^{1/10} \le 1 - p/10$ for $p \le 2/3$, and $3 \cdot 9^{10} > 10^{10}$ giving $1 - (1/3)^{1/10} > 1/10 > p/10$ for $p > 2/3$), so $L \coloneqq \rho_0 / q > 40{,}000 (\ln N_0)^2 \ln(e r_{\mathrm{eff}})$.

We split into three regimes at $(\rho_0, \cF_0)$. First, suppose $N_0 < 3000$ or $r_{\mathrm{eff}} \le \frac{7}{28{,}800} L$. For $2 \le N_0 < 3000$, checking the four intervals $[1, 5]$, $[6, 90]$, $[91, 1200]$, and $[1201, 2999]$ confirms that $L / 3600 \ge \frac{100}{9} (\ln \max(2, r_{\mathrm{eff}}))^2 \ln(e r_{\mathrm{eff}}) > r_{\mathrm{eff}}$, so $\rho_0 \ge 3600 r_{\mathrm{eff}} q$ in either subcase and Lemmas~(lem:small-edge)(1) and~(lem:hardcore)(3) give $\tau_q(\cF_0) < 1.0342\,q B_{\rho_0}(\cF_0)$.

Second, suppose $N_0 \ge 3000$, $r_{\mathrm{eff}} > \frac{7}{28{,}800} L$, and $M_{\rho_0}(\cF_0) \le 1/50$. Convexity yields $e^{M_{\rho_0}} - 1 \le 50(e^{1/50} - 1) M_{\rho_0}$, and~(eq:sprinkle) in Lemma~(lem:sprinkle) together with Lemma~(lem:hardcore)(3) gives $\tau_q(\cF_0) < 1.213\,q B_{\rho_0}(\cF_0)$.

Third, suppose $N_0 \ge 3000$, $r_{\mathrm{eff}} > \frac{7}{28{,}800} L$, and $M_{\rho_0}(\cF_0) > 1/50$. Then $B_{\rho_0}(\cF_0) > \frac{1/50}{\ln 3} > 0.0182$, $\widetilde{\Psi}_0(\cF_0) \le \frac{13}{10} B_{\rho_0}(\cF_0)$, and $\sum_{a = 0}^{s - 1} e^{-k_a} < 10^{-260}$ (since $k_a \ge 624$), so~(eq:backward-ind) in Proposition~(prop:backward) at $i = 0$ yields $\tau_q(\cF_0) < 1.3446\,q B_{\rho_0}(\cF_0)$.

In all three regimes, substituting~(eq:mvt-rho0) gives
\begin{align*}
  \tau_q(\cF_0) &< \frac{10}{9} \cdot 1.3446\,\frac{q}{-\ln(1 - p)} M_p(\cF_0) \\
  &= 1.494\,\frac{q}{-\ln(1 - p)} M_p(\cF_0) < \frac{3}{2}\,\frac{q}{-\ln(1 - p)} M_p(\cF_0).
\end{align*}
Rearranging and using $-\ln(1 - p) > p$ establishes~(eq:cover-prob-conc) and completes the proof.

## Colour Concentration, Hybrid Domination, and Rainbow Pre-Embedding

This section establishes the first-round rainbow pre-embedding property (Proposition~(prop:lemmaA)) together with the uniform-separation and colour-concentration events on $\mathbf{U}$. Enveloping every heavy cover root $x \in X$ inside the $2$-section interior $\phi_0(W_\bullet)$ of a pre-embedded gadget keeps the outer boundary $\phi_0(\partial W)$ completely disjoint from $X$ for the second-round Local Lemma. Moreover, starting from a single root vertex, each layer multiplies our family of partial embeddings by at most $\omega = n^{\varepsilon'}$, so reaching $n$ partial embeddings (where the exponential failure bound $\exp(-\omega^4 n)$ beats $\binom{n}{\le \delta n}$) requires $\Omega(\ln n / \ln \omega)$ layers; we realize this with $t = \lceil 2/\varepsilon' \rceil + 1$ nested shells.

### Parameters, \texorpdfstring{$2$
{2}-section geometry, and statement of Proposition~(prop:lemmaA)}

Fix integers $k \ge 3$ and $\Delta \ge 1$, and a real $\varepsilon' \in (0, 1/20]$. Define the integer and palette parameters
\begin{gather*}
  s \coloneqq \left\lceil \frac{1}{\varepsilon'} \right\rceil, \qquad
  t \coloneqq \left\lceil \frac{2}{\varepsilon'} \right\rceil + 1, \qquad
  K \coloneqq \left\lceil \frac{k^2 \Delta}{\varepsilon'} \right\rceil^t, \qquad
  D \coloneqq 2\left\lceil \frac{2 K}{\varepsilon'} \right\rceil + 1, \\
  N_{\mathrm{gad}} \coloneqq K \cdot t^K \cdot 2^{\binom{K}{k}}, \qquad
  C_{\mathrm{rbw}} \coloneqq 32 \Delta 11^{2k}, \qquad
  \gamma_{\mathrm{res}} \coloneqq \frac{1}{32 \Delta 11^k}, \\
  Q_{\mathrm{dense}}(n) \coloneqq \left\lceil \frac{C_{\mathrm{rbw}} n}{4 k} \right\rceil, \qquad
  Q_{\mathrm{bday}}(n) \coloneqq n^{2k + 1}.
\end{gather*}
Throughout Sections~(sec:preembed)--(sec:master-proof), take $n \ge n_0(k, \Delta, \varepsilon')$ sufficiently large depending only on $(k, \Delta, \varepsilon')$, and for $p_1 \in (0, 1)$ write $\omega \coloneqq n^{\varepsilon'}$, $\delta \coloneqq \omega^{-1} = n^{-\varepsilon'}$, and $M \coloneqq n^{\varepsilon'/2} = \sqrt{\omega}$. For each integer $Q \in [Q_{\mathrm{dense}}(n), Q_{\mathrm{bday}}(n))$, fix a deterministic palette partition
\begin{equation}
\begin{gathered}
  [Q] = Q_0^{(Q)} \sqcup Q_1^{(Q)} \sqcup \dots \sqcup Q_s^{(Q)}, \qquad
  Q_{\mathrm{res}}^{(Q)} \coloneqq \bigsqcup_{j = 1}^s Q_j^{(Q)}, \\
  |Q_1^{(Q)}| = \dots = |Q_s^{(Q)}| = m_Q \coloneqq \left\lfloor \frac{\gamma_{\mathrm{res}} Q}{s} \right\rfloor.
\end{gathered}
\end{equation}
Allocating a constant fraction $\gamma_{\mathrm{res}} Q$ in~(eq:palette-part) rather than a fixed $O(n^{1 - \varepsilon'})$ colour reserve ensures that the reserved palette never vanishes relative to $Q$ even as $Q$ approaches $n^{2k + 1}$; specifically, for $n$ sufficiently large and every $Q \in [Q_{\mathrm{dense}}(n), Q_{\mathrm{bday}}(n))$, we have $m_Q \ge \frac{\gamma_{\mathrm{res}} Q}{2 s} \ge \frac{11^k n}{8 k s} > 4 \binom{K}{k} \delta n$ and $|Q_{\mathrm{res}}^{(Q)}| = s m_Q \le \gamma_{\mathrm{res}} Q$.

Our pre-embedding and cover-bound arguments run on a three-rung exponent ladder $\omega^8 \to \omega^7 \to q = \omega^{-6} p_1$: keeping an $\omega^1$ gap between the $\omega^8$ global legality bound and the $\omega^7$ easy-extension threshold forces hard-extension closure (Lemma~(lem:closure)) to terminate in bounded size, while the remaining $\omega^1$ gap down to $q = \omega^{-6} p_1$ absorbs per-edge combinatorial factors in Section~(sec:cover-bound). Likewise, separating gadget parts by distance $D = 2 \lceil 2 K / \varepsilon' \rceil + 1$ forces any cover component bridging $s_i \ge 2$ parts to cross $s_i$ edge-disjoint shells of depth $\lfloor D / 2 \rfloor \ge K / \varepsilon'$, paying $\omega^{e(B_i)} \ge n^{K s_i}$ against the at most $K s_i$ pinned vertices.

Let $\cH_n^{(k)}(\Delta, \varepsilon', p_1)$ be the family of all $k$-graphs $H$ on $[n]$ with $\Delta(H) \le \Delta$ such that every sub-hypergraph $F \subseteq H$ with $e(F) \ge 1$ satisfies $n^{v(F)} p_1^{e(F)} \ge \omega^{8 e(F)} n$. Call any finite $k$-graph $L$ *legal* (at $(n, \varepsilon', p_1)$) if every $F \subseteq L$ with $e(F) \ge 1$ satisfies $n^{v(F)} p_1^{e(F)} \ge \omega^{8 e(F)} n$.

Given a $k$-graph $H$, its *$2$-section* is the simple graph on $V(H)$ joining distinct $u, w$ whenever $\{u, w\} \subseteq e$ for some $e \in E(H)$; connectedness, connected components, and graph distance $d_H(\cdot, \cdot)$ always refer to the $2$-section. For $A, W \subseteq V(H)$, define
\begin{equation}
  N_H[A] \coloneqq A \cup \bigcup_{\substack{e \in E(H) \\ e \cap A \neq \emptyset}} e, \qquad
  W_\bullet \coloneqq \bigl\{w \in W : N_H[\{w\}] \subseteq W\bigr\}, \qquad
  \partial W \coloneqq W \setminus W_\bullet.
\end{equation}
Four immediate $2$-section facts follow directly from~(eq:two-sec-defs) and $\Delta(H) \le \Delta$: (a) $|N_H[A]| \le ((k - 1)\Delta + 1)|A| \le k \Delta |A|$ and every closed ball $B_H(v, R) = \{u : d_H(u, v) \le R\}$ has size at most $(k \Delta)^R$; (b) if $H[A]$ is $2$-section connected, so is $H[N_H[A]]$; (c) whenever $T_0 \subseteq \dots \subseteq T_t$ satisfies $N_H[T_{i - 1}] \subseteq T_i$ for all $1 \le i \le t$, setting $J_i = H[T_i]$ gives $T_{t - 1} \subseteq (T_t)_\bullet$, $\partial(T_t) \subseteq T_t \setminus T_{t - 1}$, and $\partial_{J_{i + 1}} J_i \subseteq T_i \setminus T_{i - 1}$ for $1 \le i \le t - 1$; and (d) if $W = W_1 \sqcup \dots \sqcup W_\ell$ has pairwise distances $d_H(W_i, W_j) \ge 2$, then $E(H[W]) = \bigsqcup_i E(H[W_i])$, $W_\bullet = \bigsqcup_i (W_i)_\bullet$, and $\partial W = \bigsqcup_i \partial W_i$.

For $R \subseteq V(H)$, a sub-hypergraph $F \subseteq H$ is an *extension* of $R$ in $H$ if $R \subsetneq V(F)$ and every $2$-section component of $F$ meets $R$. Writing $\tv(F) \coloneqq |V(F) \setminus R| \ge 1$ and $\te(F) \coloneqq |E(F) \setminus E(F[R])| \ge 1$, call $F$ *easy* if $n^{\tv(F)} p_1^{\te(F)} \ge \omega^{7 \te(F)}$, and *hard* otherwise. A subset $W \subseteq V(H)$ is *$(K, D)$-suitable* in $H$ if $W = W_1 \sqcup \dots \sqcup W_\ell$ ($\ell \ge 0$) with $1 \le |W_i| \le K$, $d_H(W_i, W_j) \ge D$ ($i \neq j$), and each $W_i$ having no hard extensions in $H$.

Finally, for $Q \in [Q_{\mathrm{dense}}(n), Q_{\mathrm{bday}}(n))$, call $(G_1, \chi_Q)$ *rainbow $(s_0, Q_{\mathrm{res*}^{(Q)})$-good for embedding $H$} if for every $X \subseteq [n]$ with $|X| \le s_0$, there exist a $(K, D)$-suitable set $W = W_1 \sqcup \dots \sqcup W_\ell \subseteq V(H)$ with $|W| \le K |X|$ and an injection $\phi_0 \colon W \hookrightarrow [n]$ such that $\phi_0(H[W]) \subseteq G_1$, $X \subseteq \phi_0(W_\bullet)$, and $\phi_0(H[W])$ is rainbow under $\chi_Q$ with colours in $Q_{\mathrm{res}}^{(Q)}$ (see Figure~(fig:two-round) for the two-round geometry).

**Proposition (Simultaneous rainbow layered-gadget pre-embedding).** 
For all $k \ge 3$, $\Delta \ge 1$, $\varepsilon' \in (0, 1/20]$, sufficiently large $n \ge n_0(k, \Delta, \varepsilon')$, and $p_1 \in (0, 1)$, let $G_1 \sim G^{(k)}(n, p_1)$ and independently $\mathbf{U} \sim \Unif([0, 1])^{\binom{[n]}{k}}$. With probability at least $1 - \exp\bigl(-\frac{1}{4} n^{4\varepsilon'}\bigr)$, the coloured hypergraph $(G_1, \chi_Q)$ is simultaneously rainbow $(\delta n, Q_{\mathrm{res}}^{(Q)})$-good for every integer $Q \in [Q_{\mathrm{dense}}(n), Q_{\mathrm{bday}}(n))$ and every $H \in \cH_n^{(k)}(\Delta, \varepsilon', p_1)$.

\begin{figure}[ht]
\centering
\begin{tikzpicture}[>=Stealth, font=\footnotesize]
  
  \begin{scope}[xshift=0cm]
    \draw[rounded corners=4pt, draw=black!35, fill=black!2] (-0.3,-2.48) rectangle (5.80,2.34);
    \node[anchor=base west, font=\footnotesize\bfseries] at (-0.16,1.98) {Round 1: Rainbow $t$-gadget in $G_1$};

    
    \draw[fill=blue!8, draw=blue!65!black, thick] (2.75,0.14) ellipse (2.80cm and 1.50cm);
    \draw[fill=teal!12, draw=teal!65!black, thick] (2.75,-0.06) ellipse (2.28cm and 1.06cm);
    \draw[fill=orange!18, draw=orange!75!black, thick] (2.75,-0.32) ellipse (1.32cm and 0.50cm);

    
    \node[circle, fill=red!75!black, inner sep=1.9pt] (vroot) at (2.18,-0.44) {};
    \node[right=3pt of vroot, font=\scriptsize] {$\phi_0(v) \in X$};

    
    \node[font=\scriptsize, text=orange!70!black] at (2.75,-0.04) {$\phi_0(T_1)$};
    \node[font=\tiny, text=teal!75!black] at (2.75,0.54) {$\phi_0(T_{t-1}) \subseteq \phi_0((W_a)_\bullet)$};
    \node[font=\tiny, text=blue!75!black] at (2.75,1.24) {$\phi_0(\partial W_a) \subseteq \phi_0(T_t \setminus T_{t-1})$};

    
    \node[circle, fill=blue!75!black, inner sep=1.6pt] (b1) at (5.22,0.36) {};
    \node[circle, fill=blue!75!black, inner sep=1.6pt] (b2) at (5.24,-0.26) {};

    
    \node[align=center, font=\scriptsize] at (2.75,-2.02)
      {Disjoint slices $Q_1^{(Q)} \sqcup \dots \sqcup Q_s^{(Q)} = Q_{\mathrm{res}}^{(Q)}$\\[1pt]
       $X \subseteq \phi_0(W_\bullet)$, so $\phi_0(\partial W_a) \cap X = \emptyset$};
  \end{scope}

  
  \begin{scope}[xshift=6.34cm]
    \draw[rounded corners=4pt, draw=black!35, fill=black!2] (-0.3,-2.48) rectangle (6.05,2.34);
    \node[anchor=base west, font=\footnotesize\bfseries] at (-0.16,1.98) {Round 2: $\Inj(U, V)$ LLL in $Q_0^{(Q)}$};

    
    \draw[rounded corners=6pt, fill=blue!8, draw=blue!65!black, thick] (0.0,0.44) rectangle (1.62,1.50);
    \node[font=\scriptsize, text=blue!70!black] at (0.81,1.30) {$\phi_0(\partial W_a)$};
    \node[circle, fill=blue!75!black, inner sep=1.6pt] (w1) at (0.55,0.94) {};
    \node[circle, fill=blue!75!black, inner sep=1.6pt] (w2) at (1.12,0.72) {};

    
    \node[circle, fill=black, inner sep=1.7pt] (u0) at (2.78,0.94) {};
    \node[above=4pt of u0, font=\scriptsize] {$w = g(u_0) \in V$};

    
    \draw[thick, red!75!black, rounded corners=5pt, fill=red!10, fill opacity=0.45]
      (0.32,0.54) -- (1.30,0.54) -- (3.04,0.68) -- (3.04,1.20) -- (0.36,1.14) -- cycle;
    \node[font=\scriptsize, text=red!75!black, anchor=west] at (3.20,1.00) {$|e \cap \partial W_a| = k - 1$};
    \node[font=\scriptsize, text=black!75, anchor=west] at (3.20,0.62) {unique $g(u_0) = w$};

    
    \draw[rounded corners=4pt, fill=teal!10, draw=teal!65!black] (0.10,-1.20) rectangle (1.36,-0.64);
    \node[font=\scriptsize, text=teal!70!black] at (0.73,-0.92) {$B_1$};
    \draw[rounded corners=4pt, fill=orange!14, draw=orange!75!black] (0.10,-2.00) rectangle (1.36,-1.44);
    \node[font=\scriptsize, text=orange!70!black] at (0.73,-1.72) {$B_2$};

    \draw[rounded corners=4pt, fill=black!7, draw=black!65] (2.06,-1.78) rectangle (3.08,-0.86);
    \node[font=\scriptsize] at (2.57,-1.32) {$T \subseteq V$};

    \draw[->, thick, teal!65!black] (1.36,-0.92) -- (2.04,-1.16);
    \draw[->, thick, orange!75!black] (1.36,-1.72) -- (2.04,-1.48);
    \node[align=left, font=\scriptsize, anchor=west] at (3.20,-1.32)
      {Distinct $B_1 \neq B_2$:\\[-1pt]
       $\{B_1 \cup T, B_2 \cup T\}$\\[-1pt]
       disjoint as $T$ varies};
  \end{scope}
\end{tikzpicture}
\caption{Left: in Round~1, each heavy cover root $\phi_0(v) \in X$ is enveloped inside the host image $\phi_0((W_a)_\bullet) \supseteq \phi_0(T_{t-1})$ of a $t$-layered rainbow gadget using reserved colour slices $Q_1^{(Q)} \sqcup \dots \sqcup Q_s^{(Q)}$, keeping $\phi_0(\partial W_a)$ disjoint from $X$. Right: in Round~2, random injections $U \hookrightarrow V$ avoid reserved colours, cover hypergraphs, and same-colour edge collisions; multi-root boundary edges ($|e \cap \partial W_a| = k - 1$) have a unique extension $g(u_0) = w$ at a fixed host vertex $w$ and stay negligible because at most $\Delta K n^{1 - \varepsilon'}$ edges meet $W$, while pairwise collisions for distinct $B_1 \neq B_2$ are controlled by independent $T$-completions whose edge pairs $\{B_1 \cup T, B_2 \cup T\}$ are disjoint as $T$ varies.}

\end{figure}

### Hard-extension closure and well-separated \texorpdfstring{$t$
{t}-gadgets}

**Lemma (Hard-extension closure).** 
Let $n \ge 2$, $\varepsilon' \in (0, 1/20]$, $p_1 \in (0, 1)$, and $H \in \cH_n^{(k)}(\Delta, \varepsilon', p_1)$. For every nonempty $S \subseteq V(H)$ such that $H[S]$ is $2$-section connected, there exists $T \subseteq V(H)$ containing $S$ such that $H[T]$ is $2$-section connected, $T$ has no hard extensions in $H$, and $|T| - |S| \le (k - 1)(e(H[T]) - e(H[S])) \le \frac{k - 1}{\varepsilon'}(|S| - 1)$, whence $|T| \le \frac{k}{\varepsilon'} |S|$ (with $T = S$ when $|S| = 1$).

**Proof.** 
Define $h(F) \coloneqq n^{v(F)} p_1^{e(F)} \omega^{-8 e(F)}$ for $F \subseteq H$; then $h(F) \ge n$ whenever $e(F) \ge 1$, $p_1 \omega^{-8} < \omega^{-8} < 1$, and $h(F) \le n^{v(F)}$. Set $S_0 \coloneqq S$ and $F_0 \coloneqq H[S_0]$. While $S_{i - 1}$ admits a hard extension $F' \subseteq H$ (not necessarily induced), put $S_i \coloneqq V(F')$ and $F_i \coloneqq H[S_i]$. Writing $\te(F_i) = e(F_i) - e(F_{i - 1}) \ge \te(F') \ge 1$ and $\Delta e = \te(F_i) - \te(F') \ge 0$, hardness of $F'$ gives
\[
  \frac{h(F_i)}{h(F_{i - 1})} = \bigl(n^{\tv(F')} p_1^{\te(F')} \omega^{-8 \te(F')}\bigr)(p_1 \omega^{-8})^{\Delta e} < \omega^{-\te(F')} \omega^{-8 \Delta e} \le \omega^{-\te(F_i)} = n^{-\varepsilon' \te(F_i)}.
\]
Adding edges on $S_i$ preserves $2$-section connectedness, and growing $S_{i - 1}$ to $S_i$ one edge of $E(F_i) \setminus E(F_{i - 1})$ at a time adds at most $k - 1$ vertices per edge, so $|S_i| - |S_{i - 1}| \le (k - 1) \te(F_i)$. By finiteness, the process stops at some $T = S_r$ ($r \ge 0$) with no hard extensions. If $r \ge 1$, then $e(F_r) \ge 1$ gives $n \le h(F_r) < h(F_0) n^{-\varepsilon'(e(F_r) - e(F_0))} \le n^{|S| - \varepsilon'(e(F_r) - e(F_0))}$, forcing $e(F_r) - e(F_0) < (|S| - 1) / \varepsilon'$ (impossible when $|S| = 1$) and $|T| - |S| \le \frac{k - 1}{\varepsilon'}(|S| - 1)$, so $|T| \le \frac{k}{\varepsilon'} |S|$.

To build gadgets that both shield their root inside the $2$-section interior and expose fresh attachment vertices at every layer, we alternate taking the closed $2$-section neighbourhood $N_H[T_{i - 1}]$ with closing hard extensions: the condition $N_H[T_{i - 1}] \subseteq T_i$ pushes each attachment boundary $\partial_{J_{i + 1}} J_i$ into the fresh shell $T_i \setminus T_{i - 1}$ and guarantees $v \in T_{t - 1} \subseteq (T_t)_\bullet$. Formally, a *$t$-gadget* for $H \in \cH_n^{(k)}(\Delta, \varepsilon', p_1)$ rooted at $v \in V(H)$ is an induced $2$-section connected sub-hypergraph $J = H[T_t]$ ($1 \le v(J) \le K$) equipped with a filtration $\{v\} = T_0 \subseteq T_1 \subseteq \dots \subseteq T_t = V(J)$ such that for each $1 \le i \le t$, $N_H[T_{i - 1}] \subseteq T_i$, $H[T_i]$ is $2$-section connected, and $T_i$ has no hard extensions in $H$. Its *stabilization index* is $t_* \coloneqq \min\{i \in \{0, \dots, t\} : T_i = T_t\}$.

**Lemma (Gadget existence, stabilization, and well-separated copies).** 
Let $H$ be a hypergraph in $\cH_n^{(k)}(\Delta, \varepsilon', p_1)$.

- For every $v \in V(H)$, setting $T_0 \coloneqq \{v\}$ and taking $T_{i + 1}$ to be the closure of $N_H[T_i]$ from Lemma~(lem:closure) ($0 \le i < t$) yields a $t$-gadget rooted at $v$ with $|T_i| \le (k^2 \Delta / \varepsilon')^i \le K$.

- In any $t$-gadget $(J, v, T_0, \dots, T_t)$ with stabilization index $t_*$ and $J_i \coloneqq H[T_i]$, we have $T_0 \subsetneq T_1 \subsetneq \dots \subsetneq T_{t_*} = \dots = T_t$, and for every $1 \le i \le t_*$, $e(J_i) > e(J_{i - 1})$ and $|\partial_{J_i} J_{i - 1}| \ge 1$.

- If $n \ge n_0(k, \Delta, \varepsilon')$ is sufficiently large, then $H$ contains $\lceil \delta n \rceil$ copies $W_1, \dots, W_{\lceil \delta n \rceil} \subseteq V(H)$ of a single $t$-gadget isomorphism type $(J, 1, T_0, \dots, T_t)$ (via filtration-preserving isomorphisms $\tau_a \colon V(J) \xrightarrow{\sim} W_a$ onto $H[W_a]$) with $d_H(W_a, W_b) \ge D$ for all $1 \le a < b \le \lceil \delta n \rceil$.

**Proof.** 
Part~(1) follows immediately by induction from the $2$-section neighbourhood bounds in Section~(sec:preembed-setup) and Lemma~(lem:closure).

For~(2), if $T_i = T_{i - 1}$ for some $i \in [t]$, then $N_H[T_{i - 1}] = T_{i - 1}$, so $T_{i - 1}$ is a union of $2$-section components of $H$; $2$-section connectedness of $J = H[T_t]$ then forces $T_{i - 1} = \dots = T_t$ and $t_* \le i - 1$. Hence $T_{i - 1} \subsetneq T_i$ for all $1 \le i \le t_*$, and $2$-section connectedness of $J_i$ produces an edge $e \in E(J_i) \setminus E(J_{i - 1})$ meeting $T_{i - 1}$, giving $|\partial_{J_i} J_{i - 1}| \ge 1$.

For~(3), relabelling each $t$-gadget rooted at $v$ onto $[r]$ ($r \in [K]$, root mapped to $1$) and recording each vertex's birth index in $[t]$ yields at most $K \cdot t^{K - 1} \cdot 2^{\binom{K}{k}} \le N_{\mathrm{gad}}$ isomorphism types, so one type occurs on a root set $R^*$ of size at least $n / N_{\mathrm{gad}}$. Because each gadget has $2$-section diameter at most $K - 1$, $d_H(W^{(u)}, W^{(v)}) < D$ implies $d_H(u, v) < D + 2 K$. Greedily selecting roots from $R^*$ and deleting closed balls of radius $D + 2 K$ (each of size at most $(k \Delta)^{D + 2 K}$) yields at least $\lceil n / (N_{\mathrm{gad}} (k \Delta)^{D + 2 K}) \rceil \ge \lceil \delta n \rceil$ copies at pairwise distance at least $D$ for $n$ sufficiently large.

### Uniform separation, colour concentration, and hybrid domination

To handle all palette sizes $Q \ge C_{\mathrm{rbw}} \max(1, e(H))$ simultaneously, we split at $Q_{\mathrm{bday}}(n) = n^{2k + 1}$. Above $Q_{\mathrm{bday}}(n)$, strict separation of the uniform labels $U_e$ makes $\chi_Q$ injective on all of $\binom{[n]}{k}$; note that strict inequality is sharp, since the non-strict pair $(0, 1/Q)$ collides under $\chi_Q(0) = \chi_Q(1/Q) = 1$. Below $Q_{\mathrm{bday}}(n)$, standard Chernoff bounds control colour codegrees, reserved-palette counts, and pairwise colour collisions.

**Lemma (Strict uniform separation and colour concentration).** 
Let $\mathbf{U} \sim \Unif([0, 1])^{\binom{[n]}{k}}$ ($n \ge k \ge 3$).

- Let $\cE_{\mathrm{sep}}$ be the event that $|U_e - U_{e'}| > n^{-(2k + 1)}$ for all distinct $e, e' \in \binom{[n]}{k}$. Then $\PP(\cE_{\mathrm{sep}}^c) < 1/n$, and on $\cE_{\mathrm{sep}}$ the colouring $\chi_Q \colon \binom{[n]}{k} \to [Q]$ is injective for every integer $Q \ge Q_{\mathrm{bday}}(n) = n^{2k + 1}$.

- For $Q \in [1, Q_{\mathrm{bday}}(n))$, define:

- for $0 \le r \le k - 1$ ($d = k - r$), $S_0 \in \binom{[n]}{r}$, and $c_0 \in [Q]$,
\[
  N_Q(S_0, c_0) \coloneqq \Bigl|\Bigl\{e \in \binom{[n]}{k} : S_0 \subseteq e,\; \chi_Q(e) = c_0\Bigr\}\Bigr|;
\]

- for $1 \le d \le k - 1$ and distinct $B_1, B_2 \in \binom{[n]}{k - d}$,
\[
  N_Q^{\mathrm{coll}}(B_1, B_2) \coloneqq \Bigl|\Bigl\{T \in \binom{[n] \setminus (B_1 \cup B_2)}{d} : \chi_Q(B_1 \cup T) = \chi_Q(B_2 \cup T)\Bigr\}\Bigr|;
\]

- for $Q \ge Q_{\mathrm{dense}}(n)$, $0 \le r \le k - 1$ ($d = k - r$), and $S_0 \in \binom{[n]}{r}$,
\[
  N_Q^{\mathrm{res}}(S_0) \coloneqq \Bigl|\Bigl\{e \in \binom{[n]}{k} : S_0 \subseteq e,\; \chi_Q(e) \in Q_{\mathrm{res}}^{(Q)}\Bigr\}\Bigr|.
\]

Let $\cE_{\mathrm{col}}$ be the event that for all $Q \in [1, Q_{\mathrm{bday}}(n))$ and all valid $(r, S_0, c_0)$ and $(d, B_1, B_2)$,
\begin{equation}
\begin{gathered}
  N_Q(S_0, c_0) < \max\!\left(\frac{2 n^d}{d!\,Q},\, M\right), \qquad
  N_Q^{\mathrm{coll}}(B_1, B_2) < \max\!\left(\frac{2 n^d}{d!\,Q},\, M\right), \\
  N_Q^{\mathrm{res}}(S_0) < \max\!\left(\frac{2 \gamma_{\mathrm{res}} n^d}{d!},\, M\right)
\end{gathered}
\end{equation}
(the third inequality for $Q \ge Q_{\mathrm{dense}}(n)$). Then for all sufficiently large $n \ge n_0(k, \Delta, \varepsilon')$, we have $\PP(\cE_{\mathrm{col}}^c) \le \exp\bigl(-\frac{1}{12} n^{\varepsilon'/2}\bigr)$.

**Proof.** 
For (1), each distinct pair $\{e, e'\}$ satisfies $\PP(|U_e - U_{e'}| \le n^{-(2k + 1)}) \le 2 n^{-(2k + 1)}$, and multiplying by $\binom{\binom{n}{k}}{2} < \frac{1}{2} n^{2k}$ gives $\PP(\cE_{\mathrm{sep}}^c) < 1/n$. For every $Q \ge n^{2k + 1}$ and $c \in [Q]$, the preimage $\{x \in [0, 1] : \lceil Q x \rceil = c\}$ has diameter $1/Q \le n^{-(2k + 1)}$, so $|U_e - U_{e'}| > n^{-(2k + 1)}$ forces $\chi_Q(e) \neq \chi_Q(e')$.

For (2), recall the elementary Chernoff bound: if $Z = \sum_i X_i$ is a sum of independent Bernoulli random variables with $\mu = \EE[Z]$ and $t \ge 2\mu > 0$, then Markov's inequality on $e^{(\ln 2) Z}$ gives $\PP(Z \ge t) \le 2^{-t} e^\mu \le (e/4)^{t/2} < e^{-t/6}$ (since $e < 49/18$ implies $e^4 < 64$).

For $N_Q(S_0, c_0)$ and $N_Q^{\mathrm{res}}(S_0)$, the indicators over $e \supseteq S_0$ are independent with means at most $\frac{n^d}{d! Q}$ and $\frac{\gamma_{\mathrm{res}} n^d}{d!}$, respectively (using $|Q_{\mathrm{res}}^{(Q)}| \le \gamma_{\mathrm{res}} Q$). For $N_Q^{\mathrm{coll}}(B_1, B_2)$, each $T \in \binom{[n] \setminus (B_1 \cup B_2)}{d}$ yields distinct $k$-sets $B_1 \cup T \neq B_2 \cup T$ colliding with probability $1/Q$, and for distinct $T \neq T'$ the pairs $\{B_1 \cup T, B_2 \cup T\}$ and $\{B_1 \cup T', B_2 \cup T'\}$ are disjoint (intersecting with $[n] \setminus (B_1 \cup B_2)$ recovers $T$), so the indicators are mutually independent with mean at most $\frac{n^d}{d! Q}$.

Every threshold in~(eq:ecol-bounds) exceeds $\max(2\mu, M)$, giving per-tuple failure at most $e^{-M/6}$. Summing over the at most $n^{2k + 1}(k n^{k - 1} n^{2k + 1} + k n^{2k - 2} + k n^{k - 1}) \le 3 k n^{5k + 1}$ tuples yields $\PP(\cE_{\mathrm{col}}^c) \le 3 k n^{5k + 1} e^{-M/6} \le e^{-M/12}$ for $n$ sufficiently large.

To apply Lemma~(lem:small-edge)(3) to rainbow gadget extensions, we must compare the real coloured random hypergraph $R_{\mathrm{real}} = \{(e, \chi(e)) : e \in G\}$ against the independent product model $R_{\mathrm{ind}} \sim V_{p/Q}(E_0 \times [Q])$. For a general hypergraph on $E_0 \times [Q]$ this comparison fails (for $F = \{\{(e, 1), (e, 2)\}\}$ at $p = 1, Q = 2$, $\PP(R_{\mathrm{real}} \in \cI) = 1 > 3/4 = \PP(R_{\mathrm{ind}} \in \cI)$), but whenever every hyperedge uses each $e \in E_0$ in at most one colour, Bernoulli's inequality acts in the exact direction needed.

**Lemma (Single-valued hybrid Bernoulli domination).** 
Let $E_0$ be a finite set, $Q \ge 1$ an integer, $p \in (0, 1)$, and $\cF \subseteq 2^{E_0 \times [Q]} \setminus \{\emptyset\}$ a hypergraph satisfying $|F \cap (\{e\} \times [Q])| \le 1$ for all $F \in \cF$ and $e \in E_0$. Sample $G \sim V_p(E_0)$ and independently $\chi \sim \Unif([Q])^{E_0}$, put $R_{\mathrm{real}} \coloneqq \{(e, \chi(e)) : e \in G\}$, and sample $R_{\mathrm{ind}} \sim V_{p / Q}(E_0 \times [Q])$. Then $\PP(R_{\mathrm{real}} \in \cI(\cF)) \le \PP(R_{\mathrm{ind}} \in \cI(\cF))$.

**Proof.** 
Enumerate $E_0 = \{e_1, \dots, e_m\}$ and define hybrid random subsets $R^{(\ell)} \subseteq E_0 \times [Q]$ ($0 \le \ell \le m$) with independent fibres $R_j^{(\ell)} \subseteq [Q]$: for $j \le \ell$, $R_j^{(\ell)}$ is empty with probability $1 - p$ and equals $\{c\}$ with probability $p/Q$ for each $c \in [Q]$; for $j > \ell$, $R_j^{(\ell)} \sim V_{p/Q}([Q])$. Then $R^{(m)} \stackrel{d}{=} R_{\mathrm{real}}$ and $R^{(0)} \stackrel{d}{=} R_{\mathrm{ind}}$.

Fix $\ell \in [m]$ and condition on $R_{\neq \ell} \coloneqq \bigcup_{j \neq \ell} (\{e_j\} \times R_j^{(\ell)})$. If $R_{\neq \ell} \notin \cI(\cF)$, both conditional survival probabilities vanish. Otherwise put
\[
  C_* \coloneqq \bigl\{c \in [Q] : \text{there is } F \in \cF \text{ with } (e_\ell, c) \in F \text{ and } F \setminus \{(e_\ell, c)\} \subseteq R_{\neq \ell}\bigr\}.
\]
Because every $F \in \cF$ meets $\{e_\ell\} \times [Q]$ in at most one point, $R_{\neq \ell} \cup (\{e_\ell\} \times R_\ell)$ lies in $\cI(\cF)$ if and only if $R_\ell \cap C_* = \emptyset$. By Bernoulli's inequality, $1 - |C_*| p / Q \le (1 - p/Q)^{|C_*|}$, so $\PP(R^{(\ell)} \in \cI(\cF) \mid R_{\neq \ell}) \le \PP(R^{(\ell - 1)} \in \cI(\cF) \mid R_{\neq \ell})$. Taking expectations and telescoping over $\ell = 1, \dots, m$ completes the proof.

### Rainbow layer extension and proof of Proposition~(prop:lemmaA
)

Fix a balanced vertex partition $[n] = V_1 \sqcup \dots \sqcup V_s$ ($\lfloor n/s \rfloor \le |V_j| \le \lceil n/s \rceil$). Call a pair $(J, L)$ of finite $k$-graphs *admissible* if $L$ is legal with $v(L) \le K$, $J = L[V(J)]$ is an induced sub-hypergraph of $L$ with $\emptyset \neq V(J) \subsetneq V(L)$ and $e(L) > e(J)$, and every extension of $V(J)$ in $L$ is easy. In particular, for any legal $L$ with $\{v\} \subsetneq V(L)$, $v(L) \le K$, and $e(L) \ge 1$, setting $J_0 = L[\{v\}] = (\{v\}, \emptyset)$ makes $(J_0, L)$ automatically admissible: every extension $F \subseteq L$ of $\{v\}$ has $\tv(F) = v(F) - 1$ and $\te(F) = e(F) \ge 1$, so legality of $L$ gives $n^{\tv(F)} p_1^{\te(F)} \ge \omega^{8 e(F)} > \omega^{7 \te(F)}$.

For an admissible pair $(J, L)$ and a nonempty multiset $\cJ = \{\psi_\alpha : \alpha \in I\}$ of injections $V(J) \hookrightarrow [n]$ of size $e(\cJ) \coloneqq |I|$, define the attachment boundary and boundary degrees by
\begin{gather*}
  \partial_L J \coloneqq \bigl\{w \in V(J) : \text{there is } e \in E(L) \setminus E(J) \text{ with } w \in e\bigr\}, \\
  d_{\cJ}^*(x) \coloneqq \bigl|\{\alpha \in I : x \in \psi_\alpha(\partial_L J)\}\bigr|, \qquad
  d_{\cJ}^*(x, y) \coloneqq \bigl|\{\alpha \in I : \{x, y\} \subseteq \psi_\alpha(\partial_L J)\}\bigr| \quad (x \neq y), \\
  \Delta^*(\cJ) \coloneqq \max_{x \in [n]} d_{\cJ}^*(x), \qquad
  \Delta_2^*(\cJ) \coloneqq \max_{x \neq y} d_{\cJ}^*(x, y).
\end{gather*}
Enforcing the pair-degree cap $\Delta_2^*(\cJ) \le 1$ is crucial for the cover double count below: whenever a candidate cover element meets $\psi_\alpha(V(J))$ in at least two vertices, those two vertices uniquely identify $\alpha \in I$.

**Lemma (Rainbow pair-avoiding admissible layer extension).** 
For all sufficiently large $n \ge n_0(k, \Delta, \varepsilon')$ and every $p_1 \in (0, 1)$, with probability at least $1 - \exp(-\frac{1}{4}\omega^4)$ over $(G_1, \mathbf{U})$, the following holds simultaneously for every $Q \in [Q_{\mathrm{dense}}(n), Q_{\mathrm{bday}}(n))$, every $j \in [s]$, every admissible pair $(J, L)$, every coloured multiset $\cJ^{\mathrm{col}} = \{(\psi_\alpha, C_\alpha) : \alpha \in I\}$ with $C_\alpha \subseteq [Q]$ ($|C_\alpha| \le \binom{K}{k}$) satisfying
\begin{equation}
  1 \le e(\cJ) \le n, \qquad
  \Delta^*(\cJ) \le \frac{K^2 e(\cJ)}{n} + 1, \qquad
  \Delta_2^*(\cJ) \le 1,
\end{equation}
and all forbidden sets $S \subseteq [n]$, $Y \subseteq \binom{[n]}{2}$, and $S_{\mathrm{col}} \subseteq Q_j^{(Q)}$ satisfying
\begin{equation}
  |S| \le \frac{n}{2 s}, \qquad
  |S| + |Y| \le \omega^3 e(\cJ), \qquad
  |Y| \le K^2 n, \qquad
  |S_{\mathrm{col}}| \le \min\!\left(\frac{1}{4} m_Q,\; \omega^3 e(\cJ)\right)\colon
\end{equation}
there exist $\alpha \in I$ and an injection $\psi' \colon V(L) \hookrightarrow [n]$ extending $\psi_\alpha$ such that

- $\psi'(E(L) \setminus E(J)) \subseteq E(G_1)$ and $\psi'(V(L) \setminus V(J)) \subseteq V_j \setminus S$;

- $\binom{\psi'(V(L) \setminus V(J))}{2} \cap Y = \emptyset$; and

- $\psi'(E(L) \setminus E(J))$ is rainbow under $\chi_Q$ with all colours in $Q_j^{(Q)} \setminus (S_{\mathrm{col}} \cup C_\alpha)$.

**Proof.** 
Fix a single input tuple $(Q, j, (J, L), \cJ^{\mathrm{col}}, S, Y, S_{\mathrm{col}})$ and set $d \coloneqq v(L) - v(J) \in [1, K - 1]$ and $r_0 \coloneqq e(L) - e(J) \in [1, \binom{K}{k}]$. For each $\alpha \in I$ and $n$ sufficiently large, $W_\alpha \coloneqq V_j \setminus (S \cup \psi_\alpha(V(J)))$ has size at least $\frac{n}{4 s}$. Among the $(|W_\alpha|)_d \ge (\frac{n}{8 s})^d$ injections $V(L) \setminus V(J) \hookrightarrow W_\alpha$, at most $\frac{d(d - 1)|Y|}{|W_\alpha|(|W_\alpha| - 1)} (|W_\alpha|)_d \le \frac{32 s^2 K^4}{n} (|W_\alpha|)_d \le \frac{1}{2} (|W_\alpha|)_d$ place two vertices on a pair in $Y$, leaving at least $\frac{1}{2} (\frac{n}{8 s})^d$ valid vertex extensions $\psi'$.

To count valid colourings, our palette lower bound $m_Q \ge \frac{\gamma_{\mathrm{res}} Q}{2 s} > 4 \binom{K}{k}$ gives $|Q_j^{(Q)} \setminus (S_{\mathrm{col}} \cup C_\alpha)| \ge \frac{3}{4} m_Q - \binom{K}{k} \ge \frac{1}{2} m_Q$ and $\frac{1}{2} m_Q - (r_0 - 1) > \frac{1}{4} m_Q \ge \frac{\gamma_{\mathrm{res}}}{8 s} Q$, yielding at least $(\frac{\gamma_{\mathrm{res}}}{8 s} Q)^{r_0}$ colour injections $\sigma \colon E(L) \setminus E(J) \hookrightarrow Q_j^{(Q)} \setminus (S_{\mathrm{col}} \cup C_\alpha)$. Thus the set $\Phi_{\mathrm{ext}}^{\mathrm{rbw}}$ of valid triples $(\alpha, \psi', \sigma)$ satisfies
\begin{equation}
  |\Phi_{\mathrm{ext}}^{\mathrm{rbw}}| \ge \frac{1}{2}\!\left(\frac{n}{8 s}\right)^d\!\left(\frac{\gamma_{\mathrm{res}}}{8 s} Q\right)^{r_0} e(\cJ).
\end{equation}

Form the single-valued $r_0$-bounded hypergraph
\[
  \cL_{\mathrm{rbw}} \coloneqq \Bigl\{\bigl\{(\psi'(e), \sigma(e)) : e \in E(L) \setminus E(J)\bigr\} : (\alpha, \psi', \sigma) \in \Phi_{\mathrm{ext}}^{\mathrm{rbw}}\Bigr\}
\]
on $\binom{[n]}{k} \times [Q]$ and put $q_2^{\mathrm{col}} \coloneqq \frac{p_1 / Q}{2 r_0}$. To lower-bound $\tau_{q_2^{\mathrm{col}}}(\cL_{\mathrm{rbw}})$, prune any cover $\cC$ of $\cL_{\mathrm{rbw}}$ to those $F_{\mathrm{col}} \in \cC$ contained in some member of $\cL_{\mathrm{rbw}}$.

Fix such an $F_{\mathrm{col}}$, let $F$ be its underlying isolate-free legal $k$-graph ($e(F) = |F_{\mathrm{col}}| \ge 1$, $n^{v(F)} p_1^{e(F)} \ge \omega^{8 e(F)} n$), and let $N_r(F)$ count pairs $(\alpha, \psi')$ whose image $\psi'(E(L) \setminus E(J))$ contains $F$ with $|V(F) \cap \psi_\alpha(V(J))| = r$. Because $J = L[V(J)]$ is induced, every edge of $F$ meets $V(F) \setminus \psi_\alpha(V(J))$, so $r \in \{0, \dots, v(F) - 1\}$ and $B \coloneqq V(F) \cap \psi_\alpha(V(J)) \subseteq \psi_\alpha(\partial_L J)$. Fixing the preimage injection $\pi \colon V(F) \hookrightarrow V(L)$ (at most $K^{v(F)} \le K^K$ choices) fixes $B = \pi^{-1}(V(J))$, and we bound $N_r(F)$ by the size of $B$.

When $r = 0$, choosing $\alpha \in I$ and the remaining $d - v(F)$ vertex images gives
\[
  N_0(F) \le e(\cJ) K^K n^{d - v(F)} \le K^K \frac{e(\cJ)}{n} n^d p_1^{e(F)} \omega^{-8 e(F)} \le K^K n^d p_1^{e(F)} \omega^{-7 e(F)}.
\]
When $r = 1$, the singleton $B = \{x\}$ allows at most $\Delta^*(\cJ) \le K^2 + 1$ choices for $\alpha \in I$, yielding $N_1(F) \le K^K (K^2 + 1) n^{d - v(F) + 1} \le K^K (K^2 + 1) n^d p_1^{e(F)} \omega^{-7 e(F)}$.

When $2 \le r \le v(F) - 1$ (with $N_r(F) \ge 1$), any two vertices in $B$ uniquely pin $\alpha \in I$ via $\Delta_2^*(\cJ) \le 1$, giving $N_r(F) \le K^K n^{d - v(F) + r}$. Splitting $\pi(F) = F_{\mathrm{root}} \sqcup F_{\mathrm{unroot}}$ into $2$-section components meeting versus disjoint from $V(J)$, inducedness of $J$ makes $(V(J) \cup V(F_{\mathrm{root}}), E(F_{\mathrm{root}}))$ an easy extension of $V(J)$ in $L$, giving $n^{v(F_{\mathrm{root}}) - r} p_1^{e(F_{\mathrm{root}})} \ge \omega^{7 e(F_{\mathrm{root}})}$, while $F_{\mathrm{unroot}}$ is empty or legal, giving $n^{v(F_{\mathrm{unroot}})} p_1^{e(F_{\mathrm{unroot}})} \ge \omega^{7 e(F_{\mathrm{unroot}})}$. Combining these two estimates yields $N_r(F) \le K^K n^d p_1^{e(F)} \omega^{-7 e(F)}$.

Summing over $0 \le r \le v(F) - 1$ and multiplying by at most $Q^{r_0 - e(F)}$ extensions of $\sigma$, each $F_{\mathrm{col}}$ hits at most $K^{K + 3} n^d p_1^{e(F)} \omega^{-7 e(F)} Q^{r_0 - e(F)}$ triples of $\Phi_{\mathrm{ext}}^{\mathrm{rbw}}$. Double counting against~(eq:phi-ext-lb) yields $w_{q_2^{\mathrm{col}}}(\cC) \ge \omega^5 e(\cJ) > \omega^4 e(\cJ)$ for $n$ sufficiently large.

By Lemmas~(lem:hybrid) and~(lem:small-edge)(3), a fixed tuple fails with probability at most $\exp(-\omega^4 e(\cJ))$. Writing $m \coloneqq e(\cJ) \in [n]$ and taking a union bound over $Q < n^{2k + 1}$, $j \in [s]$, $(J, L)$ (at most $K 2^{K + \binom{K}{k}}$ pairs), $m \in [n]$, $\cJ^{\mathrm{col}}$ (at most $(n^K \cdot 2 Q^{\binom{K}{k}})^m \le \allowbreak n^{(K + 1 + (2k + 1)\binom{K}{k}) m}$), $S \sqcup Y$ (at most $2 n^{2\omega^3 m}$), and $S_{\mathrm{col}}$ (at most $2 n^{(2k + 1)\omega^3 m}$), we obtain total failure probability at most $\exp(-\frac{1}{4}\omega^4)$ for $n$ sufficiently large (since $(2k + 4)\omega^3 \ln n < \frac{1}{2}\omega^4$).

**Proof (Proof of Proposition~(prop:lemmaA)).** 
Condition on the event of Lemma~(lem:layer-ext) (probability at least $1 - \exp(-\frac{1}{4} n^{4\varepsilon'})$), and fix $Q \in [Q_{\mathrm{dense}}(n), Q_{\mathrm{bday}}(n))$ and $H \in \cH_n^{(k)}(\Delta, \varepsilon', p_1)$.

We first show that for any $j \in [s]$, any $t$-gadget $(J, v, T_0, \dots, T_t)$ ($J_i = H[T_i]$, stabilization index $t_*$), and any $U, S, X \subseteq [n]$ and $S_{\mathrm{col}} \subseteq Q_j^{(Q)}$ with $U \neq \emptyset$, $|S| \le \omega^2 |U|$, $|S| + |X| \le \frac{n}{4 s}$, and $|S_{\mathrm{col}}| \le \min(\frac{1}{4} m_Q, \omega^2 |U|)$, there exists an injection $\psi \colon V(J) \hookrightarrow [n]$ with $\psi(J) \subseteq G_1$ rainbow in $Q_j^{(Q)} \setminus S_{\mathrm{col}}$, $\psi(v) \in U$, $\psi(V(J) \setminus \{v\}) \subseteq V_j \setminus S$, and $\psi(T_t \setminus T_{t - 1}) \cap X = \emptyset$.

Initialize $\cJ_0^{\mathrm{col}} \coloneqq \{(\psi_x, \emptyset) : x \in U\}$ with $\psi_x(v) = x$. If $t_* = 0$, then $V(J) = \{v\}$ and any $x \in U$ suffices. If $1 \le t_* < t$, then $T_t \setminus T_{t - 1} = \emptyset$ and $(J_0, J)$ is automatically admissible by Lemma~(lem:gadgets)(2), so a single application of Lemma~(lem:layer-ext) to $(Q, j, (J_0, J), \cJ_0^{\mathrm{col}}, S, \emptyset, S_{\mathrm{col}})$ yields $\psi$.

Suppose instead that $t_* = t$. By our $2$-section filtration property and Lemma~(lem:gadgets)(2), every $(J_i, J_{i + 1})$ ($0 \le i \le t - 1$) is admissible and satisfies $\partial_{J_{i + 2}} J_{i + 1} \subseteq V(J_{i + 1}) \setminus V(J_i)$ for $0 \le i \le t - 2$. Define $a_0 \coloneqq |U|$ and $a_{i + 1} \coloneqq \min(\lfloor \omega a_i \rfloor, n)$ ($0 \le i \le t - 2$). We must have $a_{t - 1} = n$, since $a_{t - 1} < n$ would give $a_{i + 1} > \sqrt{\omega} a_i$ for all $i$ and $n > a_{t - 1} > \omega^{(t - 1)/2} \ge n$.

Inductively for $i = 0, \dots, t - 2$, take a maximal multiset $\cJ_{i + 1}^{\mathrm{col}}$ of rainbow copies $(\psi', C')$ of $J_{i + 1}$ in $G_1$ with $C' = \chi_Q(\psi'(E(J_{i + 1}))) \subseteq Q_j^{(Q)} \setminus S_{\mathrm{col}}$, $\psi'(v) \in U$, $\psi'(V(J_{i + 1}) \setminus \{v\}) \subseteq V_j \setminus S$, $\Delta^*(\cJ_{i + 1}) \le \frac{K^2 a_{i + 1}}{n} + 1$, and $\Delta_2^*(\cJ_{i + 1}) \le 1$ (measured on $\partial_{J_{i + 2}} J_{i + 1}$).

If $e(\cJ_{i + 1}) < a_{i + 1}$, setting $S^* \coloneqq \{x : d_{\cJ_{i + 1}}^*(x) > \frac{K^2 a_{i + 1}}{n}\}$ and $Y' \coloneqq \{\{x, y\} : d_{\cJ_{i + 1}}^*(x, y) = 1\}$ gives $|S^*| < \min(n/K, K a_{i + 1})$, $|Y'| < \frac{1}{2} K^2 a_{i + 1} < K^2 n$, $|S \cup S^*| < \frac{n}{2 s}$, and $|S \cup S^*| + |Y'| \le 2\omega^2 a_i < \omega^3 a_i$, verifying~(eq:layer-deg) and~(eq:layer-forb) so that Lemma~(lem:layer-ext) extends some member of $\cJ_i^{\mathrm{col}}$ to contradict maximality. Truncating $\cJ_{i + 1}^{\mathrm{col}}$ to size $a_{i + 1}$ advances the induction, and a final application of Lemma~(lem:layer-ext) to $(Q, j, (J_{t - 1}, J_t), \cJ_{t - 1}^{\mathrm{col}}, S \cup X, \emptyset, S_{\mathrm{col}})$ yields $\psi$.

Now let $X \subseteq [n]$ satisfy $|X| \le \delta n$ (trivial if $X = \emptyset$), and let $W_1, \dots, W_{\lceil \delta n \rceil} \subseteq V(H)$ be the well-separated copies of $(J, v, T_0, \dots, T_t)$ given by Lemma~(lem:gadgets)(3). Set $R_0 \coloneqq X$. For $r = 1, \dots, s$, choose a maximal family $\cF_r$ of pairwise vertex-disjoint and pairwise colour-disjoint rainbow copies $\psi$ of $J$ in $G_1$ with colours in $Q_r^{(Q)}$, $\psi(v) \in R_{r - 1}$, $\psi(V(J) \setminus \{v\}) \subseteq V_r \setminus R_{r - 1}$, and $\psi(T_t \setminus T_{t - 1}) \cap X = \emptyset$, and put $R_r \coloneqq R_{r - 1} \setminus \{\psi(v) : \psi \in \cF_r\}$.

We claim that $|R_r| \le \omega^{-1} |R_{r - 1}|$ for every $r \in [s]$. Otherwise, applying the gadget-embedding claim with $U = R_r$, $S = R_{r - 1} \cup \bigcup_{\psi \in \cF_r} \psi(V(J))$ ($|S| \le K |R_{r - 1}| < \omega^2 |R_r|$, $|S| + |X| \le (K + 1)\delta n \le \frac{n}{4 s}$), and $S_{\mathrm{col}} = \bigcup_{\psi \in \cF_r} \chi_Q(\psi(E(J)))$ ($|S_{\mathrm{col}}| \le \binom{K}{k}|R_{r - 1}| \le \min(\omega^2 |R_r|, \frac{1}{4} m_Q)$ for $n$ sufficiently large) contradicts maximality of $\cF_r$. Hence $|R_s| \le \omega^{-s} |X| < 1$, forcing $R_s = \emptyset$ and partitioning $X = X_1 \sqcup \dots \sqcup X_s$ where $X_r = \{\psi(v) : \psi \in \cF_r\}$.

Finally, extract a vertex-disjoint subcollection backwards for $r = s, \dots, 1$ by keeping
\[
  \cF'_r \coloneqq \Bigl\{\psi \in \cF_r : \psi(v) \in X_r \setminus \bigcup_{i = r + 1}^s \bigcup_{\psi' \in \cF'_i} \psi'(V(J))\Bigr\}.
\]
Every vertex of $X$ is covered by $\cF' \coloneqq \bigsqcup_{r = 1}^s \cF'_r = \{\psi_1, \dots, \psi_\ell\}$ ($\ell \le |X|$): if $x \in X_r$ is dropped from $\cF_r$, it already lies in $\psi'(T_{t - 1})$ for some $\psi' \in \cF'_i$ ($i > r$). Because the sets $V_r$ and the slices $Q_r^{(Q)}$ are pairwise disjoint across $r \in [s]$, the copies in $\cF'$ are pairwise vertex-disjoint and pairwise colour-disjoint in $Q_{\mathrm{res}}^{(Q)}$. Setting $W \coloneqq W_1 \sqcup \dots \sqcup W_\ell$ ($|W| \le K |X|$) and $\phi_0|_{W_a} \coloneqq \psi_a \circ \tau_a^{-1}$ embeds $H[W]$ rainbow into $(G_1, \chi_Q)$ with $X \subseteq \phi_0(W_\bullet)$ by the $2$-section interior and disjointness properties from Section~(sec:preembed-setup).

## Deterministic Rainbow Cover Bound via the Lu--Sz\'ekely Local Lemma

For $n$-vertex $k$-graphs $G_1, H$ on $[n]$ and a colouring $\chi_Q \colon \binom{[n]}{k} \to [Q]$, define the rainbow residual hypergraph on $V_0 = \binom{[n]}{k}$ by
\begin{equation}
  \cF_{H, \chi_Q}(G_1) \coloneqq \Bigl\{E(\phi(H)) \setminus E(G_1) : \phi \in \Bij(V(H), [n]),\; \phi(H) \text{ is rainbow under } \chi_Q\Bigr\}.
\end{equation}
This section proves that on the colour-concentration and pre-embedding events, any $H$ not already rainbow-embedded in $G_1$ satisfies $\tau_q(\cF_{H, \chi_Q}(G_1)) \ge \frac{2}{k} \delta n$ at $q = \omega^{-6} p_1$ for the family~(eq:residual-hyp).

The proof separates two regimes. When $e(H) \le n/(4k)$, the palette size $Q \ge C_{\mathrm{rbw}} e(H)$ can be much smaller than $n$, so we cannot reserve a separate Round-1 palette; instead we set $W = \emptyset$ and map only the at most $k e(H) \le n/4$ non-isolated vertices into $[n] \setminus X$ via a random injection. When $e(H) > n/(4k)$, we have $Q \ge Q_{\mathrm{dense}}(n)$, so Proposition~(prop:lemmaA) embeds $W$ in $Q_{\mathrm{res}}^{(Q)}$ and we complete $U = V(H) \setminus W$ onto $V = [n] \setminus \phi_0(W)$ inside $Q_0^{(Q)}$. In both regimes, a palette of size $Q = (1 + \eta) e(H)$ with small $\eta > 0$ fails the Local Lemma: the weighted collision sum at a degree-$\Delta$ vertex scales as $\Theta(2^{2k} \Delta / (1 + \eta))$ (and even the bare collision expectation $\approx \Delta / (1 + \eta)$ exceeds $1$ for $\Delta \ge 2$ and $\eta < \Delta - 1$), necessitating the linear scale $Q \ge C_{\mathrm{rbw}}(k, \Delta) e(H)$. Meanwhile, multi-root boundary edges with $|e \cap \partial W_a| = k - 1$ have $\tv(\{e\}) = 1 < k - 1$ and unique map $g(u_0) = w$, remaining negligible because at most $\Delta K n^{1 - \varepsilon'}$ edges touch $W$ and $\phi_0(\partial W) \cap X = \emptyset$.

### The Lu--Sz\'ekely Local Lemma on random injections

Let $U$ and $V$ be finite sets with $1 \le |U| \le |V| = n'$, and endow $\Inj(U, V)$ with the uniform probability measure ($|\Inj(U, V)| = (n')_{|U|}$). Given a finite family of partial injections $g_i \colon U_i \hookrightarrow V$ ($U_i \subseteq U$, $i \in I$), define $A_i \coloneqq \{\tilde{\phi} \in \Inj(U, V) : \tilde{\phi}|_{U_i} = g_i\}$ (so $\PP(A_i) = 1 / (n')_{|U_i|}$), write $i \sim j$ ($i \neq j$) if $(U_i \cap U_j) \cup (g_i(U_i) \cap g_j(U_j)) \neq \emptyset$, and set $\Gamma(i) \coloneqq \{j \in I \setminus \{i\} : i \sim j\}$. Because this overlap graph contains the Lu--Sz\'ekely conflict graph (cf.\ Campos, Morris, Morris, and Riordan~\cite[Section~2.2]{CMMR2026}), the negative-dependency theorem of Lu and Sz\'ekely~\cite[Theorem~1, Lemma~3]{LuSzekely2007} combined with the Erd\H{o}s--Spencer Lopsided Lov\'asz Local Lemma~\cite{ErdosSpencer1991} gives the following criterion.

**Lemma (Lu--Sz\'ekely Local Lemma on $\Inj(U, V)$).** 
For any finite family $\{g_i \colon U_i \hookrightarrow V\}_{i \in I}$ of partial injections on $1 \le |U| \le |V| = n'$, if reals $x_i \in [0, 1)$ satisfy $\PP(A_i) \le x_i \prod_{j \in \Gamma(i)} (1 - x_j)$ for all $i \in I$, then $\PP\bigl(\bigcap_{i \in I} A_i^c\bigr) \ge \prod_{i \in I} (1 - x_i) > 0$.

### Deterministic rainbow cover bound

**Proposition (Deterministic rainbow rooted $k$-graph cover bound).** 
Let $k \ge 3$, $\Delta \ge 1$, $\varepsilon' \in (0, 1/20]$, $n \ge n_0(k, \Delta, \varepsilon')$ be sufficiently large, $p_1 \in (0, 1)$, and $q \coloneqq \omega^{-6} p_1$. Let $H \in \cH_n^{(k)}(\Delta, \varepsilon', p_1)$ satisfy $e(H) \ge 2$, and let $Q$ be an integer with $C_{\mathrm{rbw}}(k, \Delta) e(H) \le Q < Q_{\mathrm{bday}}(n)$. Assume that $\chi_Q$ satisfies $\cE_{\mathrm{col}}$ (Lemma~(lem:colour-conc)(2)), and in the dense regime $e(H) > \frac{n}{4 k}$ (where $Q \ge Q_{\mathrm{dense}}(n)$) assume further that $(G_1, \chi_Q)$ is rainbow $(\delta n, Q_{\mathrm{res}}^{(Q)})$-good for embedding $H$. If $\emptyset \notin \cF_{H, \chi_Q}(G_1)$, then $\cF_{H, \chi_Q}(G_1) \neq \emptyset$ and
\begin{equation}
  \tau_q\bigl(\cF_{H, \chi_Q}(G_1)\bigr) \ge \frac{2}{k}\,\delta n = \frac{2}{k}\,n^{1 - \varepsilon'}.
\end{equation}

**Proof.** 
Suppose for contradiction that some $\cC \subseteq 2^{\binom{[n]}{k}} \setminus \{\emptyset\}$ covers $\cF_{H, \chi_Q}(G_1)$ with $w_q(\cC) < \frac{2}{k} \delta n$ (if $\cF_{H, \chi_Q}(G_1) = \emptyset$, take $\cC = \emptyset$, so the contradiction simultaneously proves $\cF_{H, \chi_Q}(G_1) \neq \emptyset$). View each $C \in \cC$ as the isolate-free $k$-graph on $V(C) = \bigcup_{e \in C} e$ ($e(C) = |C| \ge 1$, $v(C) \le k e(C)$), set $\cC_v \coloneqq \{C \in \cC : v \in V(C)\}$, and define the heavy-root set $X \coloneqq \{v \in [n] : w_{q/2}(\cC_v) \ge 1\}$. Since $t 2^{-t} \le 1/2$ for all integers $t \ge 1$, double counting gives
\begin{equation}
  |X| \le \sum_{v \in [n]} w_{q/2}(\cC_v) = \sum_{C \in \cC} v(C) \left(\frac{q}{2}\right)^{e(C)} \le \frac{k}{2}\,w_q(\cC) < \delta n.
\end{equation}

We define $(W, \phi_0, U, V)$ according to the edge count of $H$. In the *sparse regime* ($2 \le e(H) \le \frac{n}{4 k}$), put $W \coloneqq \emptyset$, $\phi_0 \coloneqq \emptyset$, $U \coloneqq \bigcup_{e \in E(H)} e$ ($1 \le |U| \le k e(H) \le n/4$), and $V \coloneqq [n] \setminus X$ ($n' \coloneqq |V| = n - |X| > n/2 > |U|$ by~(eq:heavy-X)); extend each $\tilde{\phi} \in \Inj(U, V)$ deterministically to $\phi \in \Bij(V(H), [n])$ by mapping isolated vertices bijectively onto $[n] \setminus \tilde{\phi}(U)$.

In the *dense regime* ($e(H) > \frac{n}{4 k}$, so $Q \ge Q_{\mathrm{dense}}(n)$), using~(eq:heavy-X), rainbow $(\delta n, Q_{\mathrm{res}}^{(Q)})$-goodness yields a $(K, D)$-suitable $W = W_1 \sqcup \dots \sqcup W_\ell \subseteq V(H)$ ($|W| \le K |X| < K \delta n \le n/2$) and an injection $\phi_0 \colon W \hookrightarrow [n]$ with $\phi_0(H[W]) \subseteq G_1$, $X \subseteq \phi_0(W_\bullet)$ (whence $\phi_0(\partial W) \cap X = \emptyset$ by $2$-section disjointness), and $\phi_0(H[W])$ rainbow in $Q_{\mathrm{res}}^{(Q)}$. Put $U \coloneqq V(H) \setminus W$, $V \coloneqq [n] \setminus \phi_0(W)$ ($|U| = |V| = n' = n - |W| \ge n/2$, $V \cap X = \emptyset$), and $\phi \coloneqq \phi_0 \sqcup \tilde{\phi}$ for $\tilde{\phi} \in \Inj(U, V)$.

Sample $\tilde{\phi} \sim \Unif(\Inj(U, V))$ and define three disjoint families of bad events $A_i = \{\tilde{\phi} : \tilde{\phi}|_{U_i} = g_i\}$ indexed by $I \coloneqq \cT_{\mathrm{cov}} \sqcup \cT_{\mathrm{un}} \sqcup \cT_{\mathrm{col}}$ as follows. First, the *cover events* $\cT_{\mathrm{cov}}$ consist of all triples $\tau = (B, C, \psi)$ where $B \subseteq H$ is isolate-free with $E(B[W]) = \emptyset$, $C \in \cC$ satisfies $E(C[\phi_0(W)]) = \emptyset$, and $\psi \colon V(B) \xrightarrow{\sim} V(C)$ is an isomorphism $B \cong C$ with $\psi|_{V(B) \cap W} = \phi_0|_{V(B) \cap W}$ and $\psi(V(B) \setminus W) \subseteq V$; we set $U_\tau \coloneqq V(B) \setminus W$ ($\tv(B) = |U_\tau| \ge 1$) and $g_\tau \coloneqq \psi|_{U_\tau}$.

Second, the *unary reserved-palette events* $\cT_{\mathrm{un}}$ are empty in the sparse regime, while in the dense regime they consist of all pairs $(e, g)$ with $e \in E(H) \setminus E(H[W])$, $U_{e, g} \coloneqq e \cap U$, and $g \colon U_{e, g} \hookrightarrow V$ satisfying $\chi_Q(\phi_0(e \cap W) \cup g(U_{e, g})) \in Q_{\mathrm{res}}^{(Q)}$.

Third, the *colour-collision events* $\cT_{\mathrm{col}}$ consist of all pairs $\sigma = (\{e_1, e_2\}, g)$ with distinct $e_1, e_2 \in E(H) \setminus E(H[W])$, $U_\sigma \coloneqq (e_1 \cup e_2) \cap U$, and $g \colon U_\sigma \hookrightarrow V$ satisfying $\chi_Q(f_1) = \chi_Q(f_2)$ for $f_a \coloneqq \phi_0(e_a \cap W) \cup g(e_a \cap U)$ ($a = 1, 2$). Any $\tilde{\phi} \in \Inj(U, V)$ avoiding all $A_i$ ($i \in I$) sends $E(H) \setminus E(H[W])$ to edges of pairwise distinct colours outside $Q_{\mathrm{res}}^{(Q)}$ (hence rainbow together with $\phi_0(H[W])$) and leaves $E(\phi(H)) \setminus E(G_1) \in \cF_{H, \chi_Q}(G_1)$ uncovered by $\cC$ (since any $C \subseteq E(\phi(H)) \setminus E(G_1)$ satisfies $E(C[\phi_0(W)]) = \emptyset$).

Put $x_i \coloneqq 2^{\nu_i} \PP(A_i) = 2^{\nu_i} / (n')_{\nu_i}$ ($\nu_i = |U_i| \ge 1$). Using the standard falling-factorial inequality $(n')_\nu \ge (n'/e)^\nu$ together with $n' \ge n/2$, $4 e < 11$, and $n > 23$, we have $x_i < (11/n)^{\nu_i} \le 11/23 < 1/2$. Because $1 - x \ge 4^{-x}$ on $[0, 1/2]$, each $i \in I$ has $\Gamma(i)$ covered by the $2 \nu_i$ vertices of $U_i \sqcup g_i(U_i)$, so Lemma~(lem:inj-lll) produces a valid $\tilde{\phi}$ once $\sum_{i : z \in U_i} x_i < 1/4$ for every $z \in U$ and $\sum_{i : w \in g_i(U_i)} x_i < 1/4$ for every $w \in V$. We bound the three families in turn.

\medskip
\noindent*Cover events $\cT_{\mathrm{cov*}$.}
Write $u_W(B) = u_{\phi_0(W)}(C)$ for the number of $2$-section components disjoint from $W$ (respectively $\phi_0(W)$). We establish three deterministic counts governing $\cT_{\mathrm{cov}}$.

First, for the rooted spanning-tree count, fix $C \in \cC$ with $E(C[\phi_0(W)]) = \emptyset$, $e(C) = t \ge 1$, and $u = u_{\phi_0(W)}(C)$. Growing each $2$-section component $F_0$ of $C$ ($e(F_0) = t_0$) from a pinned root along canonical bridging edges yields at most $(\Delta(k - 1)!)^{t_0}$ injective homomorphisms $F_0 \hookrightarrow H$. Multiplying across components (one root choice for components meeting $\phi_0(W)$ and at most $n$ for unrooted components) gives at most $(\Delta(k - 1)!)^t n^u$ pairs $(B, \psi)$ with $(B, C, \psi) \in \cT_{\mathrm{cov}}$, and at most $(\Delta(k - 1)!)^t n^{u - 1}$ when pinning $\psi(z) = w$ for $z \in U$ and $w$ in an unrooted component of $C$.

Second, for the bridging weight bound, consider any isolate-free $B \subseteq H$ with $E(B[W]) = \emptyset$ and factor over $2$-section components $B_i$ of $B$ using $p_1 = \omega^6 q$. If $V(B_i) \cap W = \emptyset$, legality gives $n^{\tv(B_i)} q^{e(B_i)} \ge \omega^{2 e(B_i)} n \ge \omega^{e(B_i)} n$; if $V(B_i) \cap W$ meets a single part $W_j$, suitability gives $n^{\tv(B_i)} q^{e(B_i)} \ge \omega^{e(B_i)}$.

If instead $V(B_i) \cap W$ meets $c_i \ge 2$ parts $W_{j_1}, \dots, W_{j_{c_i}}$, then the $L = \lfloor D/2 \rfloor \ge K / \varepsilon'$ distance shells $0, \dots, L - 1$ around each $W_{j_a}$ along $B_i$ are pairwise edge-disjoint across $a \in [c_i]$ (since $2 L - 1 \le D - 1$). Thus $e(B_i) \ge c_i L \ge K c_i / \varepsilon'$ and $\omega^{e(B_i)} \ge n^{K c_i}$, so $\tv(B_i) \ge v(B_i) - K c_i$ gives
\begin{equation}
  n^{\tv(B_i)} q^{e(B_i)} \ge \omega^{2 e(B_i)} n^{1 - K c_i} \ge \omega^{e(B_i)}.
\end{equation}
Multiplying~(eq:bridge-multi) and the single-part and unrooted bounds across all components of $B$ yields $n^{\tv(B)} q^{e(B)} \ge \omega^{e(B)} n^{u_W(B)}$.

Third, for the connected rooted count, an Euler-tour DFS transcript in the line graph $L(H)$ ($\Delta(L(H)) \le k(\Delta - 1)$) starting from a least edge containing $z \in V(H)$ (at most $\Delta$ choices) uniquely encodes each $2$-section connected $b$-edge $B_1 \subseteq H$ through $z$ using $2(b - 1)$ push/pop bits and $b - 1$ neighbour indices, giving at most $\Delta \cdot 4^{b - 1} (k\Delta)^{b - 1} = \frac{1}{4 k} (4 k \Delta)^b$ such $B_1$.

Because every $w \in V \cup \phi_0(\partial W)$ lies outside $X$, we have $w_{q/2}(\cC_w) < 1$ and hence $|\{C \in \cC_w : e(C) = t\}| < (2/q)^t$. Set $\rho_1 \coloneqq \frac{2 \Delta (k - 1)! 11^k}{\omega} \le \frac{1}{128}$ and $\rho_2 \coloneqq \frac{8 \Delta^2 k! 11^k}{\omega} \le \frac{1}{16}$ (for $n$ sufficiently large), and note $\sum_{\nu = 1}^{k t} (11/n)^\nu n^\nu < \frac{11}{10} 11^{k t}$. For $w \in V$, combining the spanning-tree and bridging bounds ($q^{-t} n^u \le \omega^{-t} n^\nu$) bounds the triples with $w \in g_\tau(U_\tau)$ and $(\tv, e, u_W) = (\nu, t, u)$ by $(2 \Delta (k - 1)! / \omega)^t n^\nu$ ($0 \le u \le t$), giving
\begin{equation}
  \sum_{\tau \in \cT_{\mathrm{cov}} : w \in g_\tau(U_\tau)} x_\tau < \frac{11}{10} \sum_{t = 1}^\infty (t + 1) \rho_1^t = \frac{11}{10}\,\frac{\rho_1(2 - \rho_1)}{(1 - \rho_1)^2} \le \frac{2805}{161{,}290} < 0.0174.
\end{equation}
For $z \in U$, let $B_1$ be the $2$-section component of $B$ containing $z$. If $V(B_1) \cap W = \emptyset$ ($1 \le u \le t$), picking $w = \psi(z) \in V$ (at most $n$ choices), $C \in \cC_w$, and $(B, \psi)$ via the pinned spanning-tree bound gives at most $(2 \Delta (k - 1)! / \omega)^t n^\nu$ triples. If $V(B_1) \cap W \neq \emptyset$ ($e(B_1) = b \in [1, t]$, $0 \le u \le t - b$), picking $B_1$ (at most $\frac{1}{4 k} (4 k \Delta)^b$ choices) fixes its least vertex $v_0 \in V(B_1) \cap W$, which lies in $\partial W$ because $E(B_1[W]) = \emptyset$; thus $w_0 \coloneqq \phi_0(v_0) \notin X$, leaving fewer than $(2/q)^t$ choices for $C \in \cC_{w_0}$ and giving at most $\frac{1}{4 k} (8 \Delta^2 k! / \omega)^t n^\nu$ triples. Summing over $t \ge 1$, $b$, $u$, and $\nu$ yields
\begin{equation}
  \sum_{\tau \in \cT_{\mathrm{cov}} : z \in U_\tau} x_\tau < \frac{11}{10}\,\frac{\rho_1}{(1 - \rho_1)^2} + \frac{11}{10}\,\frac{\rho_2}{(1 - \rho_2)^3} \le \frac{1408}{161{,}290} + \frac{2816}{33{,}750} < 0.0922.
\end{equation}

\medskip
\noindent*Unary reserved-palette events $\cT_{\mathrm{un*}$ (dense regime only).}
On $\cE_{\mathrm{col}}$, we have $d!\,N_Q^{\mathrm{res}}(S_0) \le 2\gamma_{\mathrm{res}} n^d + d!\,M$ for all $1 \le d \le k$. For $z \in U$, at most $\Delta$ edges $e \ni z$ ($d = |e \cap U|$) contribute at most $\Delta \cdot 11^k \bigl(2\gamma_{\mathrm{res}} + \frac{k! M}{n}\bigr) < \frac{1}{16} + 0.001$ for $n$ sufficiently large.

For $w \in V$, edges with $d = 1$ meet $W$ (at most $\Delta K n^{1 - \varepsilon'}$ edges, each having one map $g(u_0) = w$, contributing at most $\frac{11 \Delta K}{\omega} < 0.001$). Pairs $(e, u_0)$ with $d \ge 2$ (at most $k e(H) \le \Delta n$ pairs, setting $S_0' = \phi_0(e \cap W) \cup \{w\}$) contribute at most $\Delta n \cdot 11^k \bigl(\frac{2\gamma_{\mathrm{res}}}{n} + \frac{(k - 1)! M}{n^2}\bigr) < \frac{1}{16} + 0.001$, totaling less than $\frac{1}{16} + 0.002$.

\medskip
\noindent*Colour-collision events $\cT_{\mathrm{col*}$.}
For an ordered pair $(e_1, e_2)$ of distinct edges in $E(H) \setminus E(H[W])$, write $P_i \coloneqq e_i \cap W$ ($r_i = |P_i|$), $Z_i \coloneqq e_i \cap U$ ($d_i = |Z_i| = k - r_i \in [1, k]$), $S \coloneqq Z_1 \cap Z_2$ ($\ell = |S|$), $a_i \coloneqq d_i - \ell$, and $\nu \coloneqq |Z_1 \cup Z_2| = d_1 + a_2 = d_2 + a_1 \in [1, 2k]$. On $\cE_{\mathrm{col}}$, both $d!\,N_Q(S_0, c_0)$ and $d!\,N_Q^{\mathrm{coll}}(B_1, B_2)$ are at most $\frac{2 n^d}{Q} + d!\,M$.

Consider first a target vertex $z \in U$ with $z \in Z_1$ and $a_2 \ge 1$. Choosing $g|_{Z_1}$ (at most $n^{d_1}$ ways) fixes $c_0 = \chi_Q(f_1)$ and $T_2 = \phi_0(P_2) \cup g(S)$ ($|T_2| = k - a_2$), leaving at most $a_2!\,N_Q(T_2, c_0)$ choices for $g|_{Z_2 \setminus Z_1}$ and weight at most $11^\nu \bigl(\frac{2}{Q} + \frac{a_2! M}{n^{a_2}}\bigr)$ per pair. Across all at most $\Delta e(H)$ pairs, the main $\frac{2}{Q}$-terms sum to at most $\frac{2 \Delta \cdot 11^{2k} e(H)}{Q} \le \frac{2 \Delta \cdot 11^{2k}}{C_{\mathrm{rbw}}} = \frac{1}{16}$.

The $M$-terms for $z \in U$ and $a_2 \ge 1$ split into three subcases, each below $0.001$ for $n$ sufficiently large: $a_2 = k$ ($\le \Delta^2 n \cdot 11^{2k} \frac{k! M}{n^k}$); $1 \le a_2 < k$ with $\ell \ge 1$ ($\le k \Delta^2 \cdot 11^{2k - 1} \frac{(k - 1)! M}{n}$); and $1 \le a_2 < k$ with $\ell = 0$, which forces $r_2 \ge 1$ ($\le \Delta^2 K n^{1 - \varepsilon'} \cdot 11^{2k - 1} \frac{(k - 1)! M}{n}$).

When $z \in U$ and $a_2 = 0$ (dense regime only, so $Z_2 \subseteq Z_1$, $r_2 \ge 1$, and $\ell = d_2 \ge 1$), there are at most $k \Delta^2$ pairs with $\nu = d_1 \le k$. If $a_1 \ge 1$, we choose $g|_{Z_2}$ and then $g|_{Z_1 \setminus Z_2}$ via $N_Q$; if $a_1 = 0$ (so $P_1 \neq P_2$), we choose $g|_S$ via $\ell!\,N_Q^{\mathrm{coll}}(\phi_0(P_1), \phi_0(P_2))$. Either way, this case contributes at most $k \Delta^2 \cdot 11^k \bigl(\frac{2}{Q} + \frac{(k - 1)! M}{n}\bigr) < 0.002$.

Consider next a host vertex $w \in V$ with $u_0 \in Z_1$, $g(u_0) = w$, and $a_2 \ge 1$. Choosing $g|_{Z_1 \setminus \{u_0\}}$ (at most $n^{d_1 - 1}$ ways) and then $g|_{Z_2 \setminus Z_1}$ via $N_Q$ gives weight at most $11^\nu \bigl(\frac{2}{n Q} + \frac{a_2! M}{n^{a_2 + 1}}\bigr)$ per triple $(e_1, e_2, u_0)$. Across all at most $k e(H)^2 \le \Delta n e(H)$ triples, the $\frac{2}{n Q}$-terms sum to at most $\frac{2 \Delta \cdot 11^{2k} e(H)}{Q} \le \frac{1}{16}$, while the $M$-terms split into $a_2 = k$, $1 \le a_2 < k$ with $\ell \ge 1$, and $1 \le a_2 < k$ with $\ell = 0$ ($r_2 \ge 1$), each below $0.001$ for $n$ sufficiently large.

When $w \in V$, $a_2 = 0$, and $a_1 \ge 1$ (dense regime, $Z_2 \subsetneq Z_1$, $r_2 \ge 1$), there are at most $k^2 \Delta^2 K n^{1 - \varepsilon'}$ triples with $\nu = d_1 \le k$. We count valid maps $g$ in three subcases: if $u_0 \in Z_2$, choose $g|_{Z_2 \setminus \{u_0\}}$ then $g|_{Z_1 \setminus Z_2}$ via $N_Q$; if $u_0 \notin Z_2$ and $a_1 \ge 2$, choose $g|_{Z_2}$ then $g|_{Z_1 \setminus (Z_2 \cup \{u_0\})}$ via $N_Q(\phi_0(P_1) \cup g(Z_2) \cup \{w\}, c_0)$; if $u_0 \notin Z_2$ and $a_1 = 1$, choose $g|_{Z_2}$ via $d_2!\,N_Q^{\mathrm{coll}}(\phi_0(P_1) \cup \{w\}, \phi_0(P_2))$. Each subcase yields at most $\frac{2 n^{\nu - 1}}{Q} + (k - 1)! M n^{\nu - 2}$ maps, contributing at most $k^2 \Delta^2 K 11^k \bigl(\frac{2}{Q \omega} + \frac{(k - 1)! M}{n \omega}\bigr) < 0.002$.

Finally, when $w \in V$ and $a_1 = a_2 = 0$ (dense regime, $Z_1 = Z_2 = S$, $P_1 \neq P_2$), there are at most $k \Delta^2 K n^{1 - \varepsilon'}$ triples with $\nu = \ell \in [1, k - 1]$. At $\ell = 1$, $g(u_0) = w$ is unique, contributing at most $\frac{11 k \Delta^2 K}{\omega} < 0.001$. For $2 \le \ell \le k - 1$, $g|_{S \setminus \{u_0\}}$ has at most $(\ell - 1)!\,N_Q^{\mathrm{coll}}(\phi_0(P_1) \cup \{w\}, \phi_0(P_2) \cup \{w\})$ choices, contributing less than $0.002$.

Summing the three families (combining~(eq:cov-sum-V) and~(eq:cov-sum-U) with the unary and collision bounds) gives $\sum_{i : z \in U_i} x_i < 0.0922 + \frac{1}{16} + \frac{1}{16} + 0.006 = 0.2232 < \frac{1}{4}$ for every $z \in U$ and $\sum_{i : w \in g_i(U_i)} x_i < 0.0174 + \frac{1}{16} + \frac{1}{16} + 0.010 = 0.1524 < \frac{1}{4}$ for every $w \in V$, contradicting Lemma~(lem:inj-lll).

## Proof of Theorem~(thm:rainbow-master
)

Fix integers $k \ge 3$ and $\Delta \ge 1$, and reals $\lambda > 0$ and $\varepsilon > 0$. If $0 < \lambda < \frac{1}{k - 1}$, then every $H \in \cU_n^{(k)}(\Delta, \lambda)$ has $e(H) = 0$, so every bijection $[n] \to [n]$ is vacuously a rainbow spanning copy of $H$ under every $\chi_Q$ with probability $1$.

Assume now that $\lambda \ge \frac{1}{k - 1}$. Set
\begin{equation}
  \varepsilon_0 \coloneqq \min\!\left(\varepsilon,\; \frac{1}{2\lambda},\; \frac{1}{2}\right) > 0, \qquad
  \varepsilon' \coloneqq \frac{\varepsilon_0}{10} \in \left(0, \frac{1}{20}\right],
\end{equation}
and for $n \ge 2$ put $p_*(n) \coloneqq n^{-1/\lambda + \varepsilon_0} \in (0, n^{-1/(2\lambda)}] \subset (0, 1)$ and $p_1(n) \coloneqq 1 - \sqrt{1 - p_*(n)} \in (\frac{1}{2} p_*(n), p_*(n))$. Notice that capping $\varepsilon_0$ by $1/2$ in~(eq:eps-choice) ensures $\varepsilon' \le 1/20$ even in the sub-$1$ regime $\frac{1}{k - 1} \le \lambda < 1$. Because rainbow containment for fixed $\mathbf{U}$ is monotone increasing in $E(G)$ and $p(n) \ge \min(1, n^{-1/\lambda + \varepsilon}) \ge p_*(n)$, we may couple $G \supseteq G_1 \cup G_2$ for mutually independent $\mathbf{U} \sim \Unif([0, 1])^{\binom{[n]}{k}}$ and $G_1, G_2 \sim G^{(k)}(n, p_1(n))$.

Take $n \ge n_0(k, \Delta, \varepsilon')$ sufficiently large depending on $(k, \Delta, \lambda, \varepsilon)$. Since $\frac{1}{2} n^{\varepsilon'} \ge 1$, we have $p_1(n) \ge n^{-1/\lambda + 9\varepsilon'}$. Every $H \in \cU_n^{(k)}(\Delta, \lambda)$ (defined in~(eq:U-family)) and every $F \subseteq H$ with $e(F) \ge 1$ satisfies $v(F) \ge 1 + e(F)/\lambda$ and therefore $n^{v(F)} p_1(n)^{e(F)} \ge \omega^{9 e(F)} n > \omega^{8 e(F)} n$, proving $\cU_n^{(k)}(\Delta, \lambda) \subseteq \cH_n^{(k)}(\Delta, \varepsilon', p_1(n))$.

Consider four events on $(\mathbf{U}, G_1)$ (independent of $G_2$): $\cE_{\mathrm{sep}}$ from Lemma~(lem:colour-conc)(1) ($\PP(\cE_{\mathrm{sep}}^c) < 1/n$), $\cE_{\mathrm{col}}$ from Lemma~(lem:colour-conc)(2) ($\PP(\cE_{\mathrm{col}}^c) \le \exp(-\frac{1}{12} n^{\varepsilon'/2})$), the event $\cE_{\mathrm{good}}^{\mathrm{rbw}}$ of Proposition~(prop:lemmaA) ($\PP((\cE_{\mathrm{good}}^{\mathrm{rbw}})^c) \le \exp(-\frac{1}{4} n^{4\varepsilon'})$), and $\cE_{\mathrm{nonempty}} \coloneqq \{E(G_1) \neq \emptyset\}$ (using $\binom{n}{k} \ge \frac{n^k}{2 k!}$ and $\lambda \ge \frac{1}{k - 1}$, $\PP(\cE_{\mathrm{nonempty}}^c) = (1 - p_1(n))^{\binom{n}{k}} \le \exp(-\frac{1}{2 k!} n^{1 + 9\varepsilon'})$).

Condition now on $(\mathbf{U}, G_1) \in \cE_{\mathrm{sep}} \cap \cE_{\mathrm{col}} \cap \cE_{\mathrm{good}}^{\mathrm{rbw}} \cap \cE_{\mathrm{nonempty}}$. Every $H \in \cU_n^{(k)}(\Delta, \lambda)$ with $e(H) \le 1$ embeds into $G_1$ by $\cE_{\mathrm{nonempty}}$ and is vacuously rainbow under $\chi_Q$ for every $Q \ge 1$.

Next fix any $H \in \cU_n^{(k)}(\Delta, \lambda)$ with $e(H) \ge 2$ and any integer $Q \in [C_{\mathrm{rbw}} e(H), Q_{\mathrm{bday}}(n))$. If $\emptyset \in \cF_{H, \chi_Q}(G_1)$, then $(G_1, \chi_Q)$ already contains a rainbow spanning copy of $H$. Otherwise,~(eq:cover-lb) in Proposition~(prop:lemmaB) gives $\cF_{H, \chi_Q}(G_1) \neq \emptyset$ and $\tau_q(\cF_{H, \chi_Q}(G_1)) \ge \frac{2}{k} n^{1 - \varepsilon'}$ at $q \coloneqq \omega^{-6} p_1(n)$. On $V_0 = \binom{[n]}{k}$, we have $r \coloneqq e(H) \le \min(\lfloor \Delta n / k \rfloor, \binom{n}{k})$, $N \le \binom{n}{k} < n^k$, and $e r \le \frac{e}{k!} n^k < n^k$, so for $n$ sufficiently large,
\begin{equation}
  C_0 (\ln N)^2 \ln(e r) < C_0 k^2(k + 1) (\ln n)^3 \le n^{6\varepsilon'} = \frac{p_1(n)}{q}.
\end{equation}
Hence~(eq:ratio-check) verifies~(eq:cover-prob-hyp), and~(eq:cover-prob-conc) in Theorem~(thm:cover-prob) gives
\begin{equation}
  \PP_{G_2}\!\Bigl(E(G_2) \in \cI\bigl(\cF_{H, \chi_Q}(G_1)\bigr) \;\Big|\; \mathbf{U}, G_1\Bigr) \le \exp\!\left(-\frac{4}{3 k} n^{1 + 5\varepsilon'}\right).
\end{equation}

To take the simultaneous union bound over~(eq:g2-fail), observe that for $m = \lfloor \Delta n / k \rfloor$, $\binom{n}{k} \le n^k / 6$ yields $|\cU_n^{(k)}(\Delta, \lambda)| \le \sum_{e = 0}^m \binom{\binom{n}{k}}{e} \le 1 + \frac{1}{5} n^{\Delta n} < \exp(\Delta n \ln n)$, while $Q_{\mathrm{bday}}(n) = n^{2k + 1} \le \exp(n \ln n)$. Since $(\Delta + 1)\ln n \le \frac{2}{3 k} n^{5\varepsilon'}$ for $n$ sufficiently large, the conditional probability that any $H \in \cU_n^{(k)}(\Delta, \lambda)$ and any $Q \in [C_{\mathrm{rbw}}\max(1, e(H)), Q_{\mathrm{bday}}(n))$ fail to have a rainbow spanning copy in $(G_1 \cup G_2, \chi_Q)$ is at most $\exp(-\frac{2}{3 k} n^{1 + 5\varepsilon'})$.

Finally, because $Q_{\mathrm{bday}}(n) - 1 \ge C_{\mathrm{rbw}}\max(1, e(H))$ for every $H \in \cU_n^{(k)}(\Delta, \lambda)$, on this same event every $H \in \cU_n^{(k)}(\Delta, \lambda)$ embeds into $G_1 \cup G_2 \subseteq G$, and by $\cE_{\mathrm{sep}}$ every such copy is automatically rainbow under $\chi_Q$ for all integers $Q \ge Q_{\mathrm{bday}}(n)$ simultaneously. Summing all five failure probabilities gives $O(1/n) = o(1)$, proving Theorem~(thm:rainbow-master). \qed

## Proofs of Theorems~(thm:bounded-degree
, \ref{thm:degen), and (thm:structured)}

All three threshold theorems combine Theorem~(thm:rainbow-master) for upper bounds with explicit extremal constructions for matching lower bounds. Because any rainbow spanning copy in $(G, \chi)$ is also an uncoloured spanning copy in $G$, any uncoloured lower-bound witness $H_n$ with $\PP(H_n \subseteq G^{(k)}(n, p)) = o(1)$ simultaneously certifies the matching rainbow lower bound. We also use repeatedly the elementary switching observation that for any integers $r \ge 2$, $v \ge r$, and $0 \le m \le \binom{v}{r}$, minimizing $\sum_{x \in [v]} d_F(x)^2$ over $m$-edge $r$-graphs $F$ on $[v]$ produces a simple almost-regular $r$-graph with $\max d_F - \min d_F \le 1$ (in particular $(r m / v)$-regular when $v \mid r m$, and satisfying $\Delta(F) \le \Delta$ whenever $r m \le \Delta v$).

### Proof of Theorem~(thm:bounded-degree
)

\noindent\textup{(1)} Every $k$-graph $F$ on $v \ge 2$ vertices with $\Delta(F) \le \Delta$ satisfies $e(F) \le M(v) \coloneqq \min\bigl(\binom{v}{k}, \lfloor \Delta v / k \rfloor\bigr)$ and $e(F)/(v - 1) \le f(v) \coloneqq M(v)/(v - 1)$ (with $f(v) = 0$ for $2 \le v < k$). For $k \le v \le v_0$, $\binom{v - 1}{k - 1} \le \Delta$ implies $f(v) = \binom{v}{k}/(v - 1)$, whose ratio $f(v + 1)/f(v) = \frac{v^2 - 1}{v^2 - (k - 1) v} > 1$ ($k \ge 3$) increases strictly up to $v_0$.

For $v \ge v_0 + 1$, $\binom{v - 1}{k - 1} \ge \binom{v_0}{k - 1} > \Delta$ gives $f(v) = \lfloor \Delta v / k \rfloor / (v - 1)$, and for $v \ge v_1$ (where $k \mid v_1$) we have $f(v) \le \frac{\Delta v}{k(v - 1)} \le \frac{\Delta v_1}{k(v_1 - 1)} = f(v_1)$. Hence $\sup_{v \ge 2} f(v) = \max_{v_0 \le v \le v_1} f(v)$. Choosing a maximizer $v^* \in \{v_0, \dots, v_1\}$ and $m^* = M(v^*)$ ($k m^* \le \Delta v^*$), degree-balancing switching ($r = k$) constructs $F^*$ on $[v^*]$ with $e(F^*) = m^*$, $\Delta(F^*) \le \Delta$, and $m_1(F^*) = f(v^*) = \lambda_{\max}(k, \Delta)$, establishing~(eq:lambda-max).

\medskip
\noindent\textup{(2)} At $\Delta = 1$, $v_0 = k$ and $v_1 = 2 k$ give $\lambda_{\max}(k, 1) = \frac{1}{k - 1}$. At $\Delta = k - 1$, $v_0 = k$ and $v_1 = 2 k$, and for $v = k + j$ ($1 \le j \le k$) we have $\lfloor (k - 1)(k + j)/k \rfloor = v - 2$, so $f(v) = (v - 2)/(v - 1)$ maximizes at $v = 2 k$ with $\frac{2 k - 2}{2 k - 1} > \frac{1}{k - 1}$. At $\Delta = k$, $v_0 = k + 1$ yields $f(k + 1) = \frac{k + 1}{k} > \frac{v}{v - 1} = f(v)$ for all $v \ge k + 2$. Monotonicity in $\Delta$ gives $\lambda_{\max}(k, \Delta) < 1$ if and only if $1 \le \Delta \le k - 1$.

\medskip
\noindent\textup{(3)} Because $k \mid v_1$ and $v_1 > v_0 \ge k$, we have
\begin{equation}
  \frac{\Delta}{k} < \frac{\Delta v_1}{k(v_1 - 1)} = f(v_1) \le \lambda_{\max}(k, \Delta) \le \frac{\Delta v_0}{k(v_0 - 1)} \le \frac{\Delta}{k - 1},
\end{equation}
so~(eq:lambda-sandwich) implies $1/\lambda_{\max}(k, \Delta) \ge (k - 1)/\Delta \ge 2/\Delta > 1/\Delta$. Moreover, $\frac{(v_0 - k + 1)^{k - 1}}{(k - 1)!} \le \binom{v_0 - 1}{k - 1} \le \Delta < \binom{v_0}{k - 1} < \frac{v_0^{k - 1}}{(k - 1)!}$ implies $x < v_0 < v_1 \le x + 2 k - 1$ for $x = ((k - 1)!\,\Delta)^{1/(k - 1)}$, whence $\frac{1}{x + 2 k - 1} \le 1 - \frac{\Delta}{k \lambda_{\max}(k, \Delta)} < \frac{1}{x}$ and $1/\lambda_{\max}(k, \Delta) = \frac{k}{\Delta}(1 - x^{-1} + O_k(x^{-2}))$.

\medskip
\noindent\textup{(4)} Every $n$-vertex $k$-graph $H$ with $\Delta(H) \le \Delta$ satisfies $m_1(H) \le \lambda^* \coloneqq \lambda_{\max}(k, \Delta)$, so Theorem~(thm:rainbow-master) yields the upper bound. Conversely, let $H_n^* = q F^* \sqcup \overline{K}_r$ ($q = \lfloor n / v^* \rfloor \ge 1$, $0 \le r < v^*$, $e^* = e(F^*) = \lambda^*(v^* - 1)$). If $H_n^* \subseteq G^{(k)}(n, p)$, then the count $N_{F^*}$ of copies of $F^*$ in $G^{(k)}(n, p)$ satisfies $N_{F^*} \ge q$; since $\EE[N_{F^*}] \le n^{v^*} p^{e^*}$ and $n / q < 2 v^*$, Markov's inequality yields~(eq:bd-lower), namely $\PP(H_n^* \subseteq G^{(k)}(n, p)) < 2 v^* (n^{1/\lambda^*} p)^{e^*}$. \qed

### Proof of Theorem~(thm:degen
)

\noindent\textup{(1)} In a $d$-degeneracy ordering $u_1, \dots, u_v$ of $F$ ($v \ge k$), the backward degrees satisfy $b_i = 0$ for $i < k$ and $b_i \le \min(d, \binom{i - 1}{k - 1})$ for $i \ge k$. Hence $e(F) = \sum_{i = k}^v b_i \le 1 + d(v - k) < d(v - 1)$ (as $k \ge 3, d \ge 1$), giving $m_1(H) < d$, and Theorem~(thm:rainbow-master) at $\lambda = d$ establishes universality at $p(n) \ge \min(1, n^{-1/d + \varepsilon})$.

\medskip
\noindent\textup{(2)} Put $s \coloneqq 2 d + k$. Since $\binom{s}{k - 1} \ge \binom{s}{2} > s d$, degree-balancing switching ($r = k - 1, v = s, m = s d$) produces a $(k - 1) d$-regular $(k - 1)$-graph $\cM$ on $[s]$; partition $E(\cM) = \cA_1 \sqcup \dots \sqcup \cA_s$ with $|\cA_x| = d$.

Writing $n = (L + 1) s + t$ ($L \ge 0$, $0 \le t < s$), partition $[n]$ into blocks $B_0, \dots, B_L$ of size $s$ and $B_{L + 1}$ of size $t$, and for each vertex $(j, x) \in B_j$ ($1 \le j \le L + 1$, $x \in [s]$) attach the $d$ hyperedges $\{S \cup \{(j, x)\} : S \in \cA_x\}$ using copies of $S$ inside $B_{j - 1}$. This yields a simple $d$-degenerate $k$-graph $H_n$ with $\Delta(H_n) \le d + (k - 1) d = k d$ and $e(H_n) = d(n - s)$ (and $e(H_{(L + 1) s})/((L + 1) s - 1) \to d$). Using $n! \le e n (n/e)^n$, the union bound over $n!$ bijections gives $\PP(H_n \subseteq G^{(k)}(n, p)) \le n!\,n^{-(n - s)} \le e n^{s + 1} e^{-n} = o(1)$ for every $p \le n^{-1/d}$.

\medskip
\noindent\textup{(3)} For $1 \le \Delta \le d$, every $\Delta$-bounded $k$-graph is $d$-degenerate, so $\lambda_{\mathrm{degen}}(k, \Delta, d) = \lambda_{\max}(k, \Delta)$ by Theorem~(thm:bounded-degree). Suppose now $d < \Delta < k d$. Set $s' \coloneqq k(2 d + k)$, $m' \coloneqq \Delta(2 d + k) < \binom{s'}{k - 1}$, and write $\Delta = k q + r$ with $0 \le r < k$ and $q \le d - 1$. Degree-balancing switching ($r_{\mathrm{unif}} = k - 1, v = s', m = m'$) produces a $(k - 1)$-graph $\cM'$ on $[s']$ in which $r s' / k$ vertices have degree $(k - 1) q + r - 1$ (assign them backward degree $b_x = q + 1 \le d$) and $(k - r) s' / k$ vertices have degree $(k - 1) q + r$ (assign them $b_x = q \le d$), so $\sum_x b_x = m'$ and $b_x + d_{\cM'}(x) = \Delta$ for every $x \in [s']$. Layering $\lfloor n / s' \rfloor - 1$ transitions as in~(2) constructs $H_n(\Delta) \in \cD_n^{(k)}(\Delta, d)$ with $e(H_n(\Delta)) \ge \frac{\Delta}{k}(n - 2 s')$, showing $\lambda_{\mathrm{degen}}(k, \Delta, d) \ge \Delta / k$ and $\PP(H_n(\Delta) \subseteq G^{(k)}(n, p)) \le e n^{2 s' + 1} e^{-n} = o(1)$ for $p \le n^{-k/\Delta}$.

Conversely, for $v \ge 2 k d + 2$, $\Delta \le k d - 1$ gives $e(F)/(v - 1) \le \frac{\Delta v}{k(v - 1)} < d$, while~(1) bounds $2 \le v \le 2 k d + 1$ strictly below $d$, so $\lambda_{\mathrm{degen}}(k, \Delta, d) < d$. Whenever $\lambda_{\mathrm{degen}} = \frac{\Delta}{k} + \eta > \frac{\Delta}{k}$, every $F$ with $v(F) > 1 + \frac{\Delta}{k \eta}$ has $e(F)/(v(F) - 1) < \frac{\Delta}{k} + \eta$, forcing finite attainment by some $F^* \in \cD_{v^*}^{(k)}(\Delta, d)$ whose spanning factor $H_n^*$ gives the matching lower bound as in Theorem~(thm:bounded-degree)(4). Finally, the $1$-degenerate star $S_n^{(k)}$ satisfies $m_1(S_n^{(k)}) = \frac{n - k + 1}{n - 1} < 1$ yet $\PP(S_n^{(k)} \subseteq G^{(k)}(n, p)) \le \binom{n}{k - 1} p^{n - k + 1} = o(1)$ for every $p \le n^{-c}$.

\medskip
\noindent\textup{(4)} Using $\psi_\infty$ from~(eq:psi-infty), the quantity $\sum_{t = 0}^{m - 1} \psi_\infty(t; k, d)$ caps the total degree of the last $m$ vertices in any $d$-degeneracy ordering, so $\beta_\infty(k, \Delta, d)$ measures the maximum possible excess of $k e(F)$ over $\Delta(v - 1)$. Once $\Delta \ge 3 d$, this suffix shortfall forces $k e(F) \le \Delta(v - 1)$, whereas below $3 d$ exceeding $\Delta / k$ requires the excess $\beta_\infty$ to clear the integrality step $g = \gcd(\Delta, k)$.

Formally, let $d < \Delta < k d$ and let $u_0, \dots, u_{v - 1}$ be a $d$-degeneracy ordering of $F \in \cD_v^{(k)}(\Delta, d)$. For $1 \le m \le v$, put $S_m \coloneqq \{u_{v - m}, \dots, u_{v - 1}\}$. Counting vertex-edge incidences $(x, e)$ with $x \in S_m$ by $\max(e) = u_{v - m + t}$ ($0 \le t < m$), the at most $d$ backward edges of $u_{v - m + t}$ contribute at most $(1 + t) d = \psi_\infty(t; k, d)$ for $t \le k - 2$, and at most $(k - 1) d + \min(d, \binom{t}{k - 1}) = \psi_\infty(t; k, d)$ for $t \ge k - 1$ (since at most $\binom{t}{k - 1}$ backward edges lie wholly inside $S_m$). Adding $d_F(x) \le \Delta$ for the $v - m$ vertices outside $S_m$ yields $k e(F) \le (v - m)\Delta + \sum_{t = 0}^{m - 1} \psi_\infty(t; k, d)$.

Because $\psi_\infty(\cdot; k, d)$ increases from $d < \Delta$ to $k d > \Delta$, the minimum defining $\beta_\infty(k, \Delta, d)$ is attained at $m^* \coloneqq |\{t \ge 0 : \psi_\infty(t; k, d) < \Delta\}| \ge 1$, giving $k e(F) \le \Delta(v - 1) + \beta_\infty$ for all $v \ge m^*$. For $k \le v < m^*$, $\psi_\infty(v - 1; k, d) < \Delta < k d$ forces $\binom{v - 1}{k - 1} < \Delta - (k - 1) d$, so $e(F) \le \frac{v}{k} \binom{v - 1}{k - 1} < \frac{v - 1}{k} \Delta$ (since $v(k - 1) d \ge 2 k d > \Delta$). When $\beta_\infty < g = \gcd(\Delta, k)$, writing $\Delta(v - 1) = k M + r_v$ ($0 \le r_v \le k - g$) gives $r_v + \beta_\infty \le k - 1$ and hence $e(F) \le M \le \frac{\Delta(v - 1)}{k}$ (strictly less when $\beta_\infty < 0$), proving $\lambda_{\mathrm{degen}}(k, \Delta, d) = \Delta/k$. Evaluating at $m = 3$ gives $\beta_\infty \le 6 d - 2\Delta \le 0 < g$ for $k \ge 4, 3 d \le \Delta < k d$, and $\beta_\infty \le 5 d + 1 - 2\Delta \le 0 < g$ for $k = 3, d \ge 3, \Delta \ge \lceil (5 d + 1)/2 \rceil$.

Conversely, to construct an exceedance witness with $e(F)/(v(F) - 1) > \Delta / k$, suppose either (Case~I) $d < \Delta \le 2 d$ and $\beta \coloneqq d \ge g$, or (Case~II) $2 d < \Delta < 3 d$, $\beta \coloneqq 3 d - \Delta \ge g$, and ($k \ge 4$ or $(k, \Delta) = (3, 2 d + 1)$). Put $s_0 \coloneqq \beta \bmod g$ and $\beta' \coloneqq \beta - s_0 \ge g \ge 1$. Choose a large integer $v$ such that $e \coloneqq \frac{\Delta(v - 1) + \beta'}{k} \in \ZZ_{> 0}$, $q \coloneqq \lfloor e / d \rfloor \ge 5$, $r_0 \coloneqq e - q d \in [0, d - 1]$, and $a \coloneqq v - q \ge d(k - 1) + 3$.

Partition $\{0, \dots, v - 1\} = A \sqcup T$ with $A = \{0, \dots, a - 1\}$ and $T = \{a, \dots, v - 1\}$, assign target degrees $f_0 = \Delta - s_0$, $f_x = \Delta$ ($1 \le x \le a - 2$), and $f_{a - 1} = \Delta - r_0$, and form the round-robin list $L$ in passes $p = 1, \dots, \Delta$ listing $\{x \in A : f_x \ge p\}$ in increasing order. Every contiguous window of $L$ of length at most $d(k - 1) < a - 2$ has pairwise distinct entries, and the first $r_0(k - 1) < a - 1$ entries of Pass~$1$ avoid $a - 1$.

We consume $L$ from left to right to form backward edges. First, give $a - 1$ a total of $r_0$ backward edges using $r_0$ chunks of size $k - 1$ paired with $\{a - 1\}$, and give $a$ a total of $d$ backward edges using $d$ chunks of size $k - 1$ paired with $\{a\}$. In Case~I ($h_1 \coloneqq \Delta - d \in [1, d]$), give each $i \in \{a + 1, \dots, v - 1\}$ a total of $h_1$ chunks of size $k - 2$ paired with $\{i - 1, i\}$ and $d - h_1$ chunks of size $k - 1$ paired with $\{i\}$. In Case~II ($h_2 \coloneqq \Delta - 2 d \in [1, d - 1]$), give $a + 1$ a total of $d$ chunks of size $k - 2$ paired with $\{a, a + 1\}$, and give each $i \in \{a + 2, \dots, v - 1\}$ a total of $h_2$ chunks of size $k - 3$ paired with $\{i - 2, i - 1, i\}$ and $d - h_2$ chunks of size $k - 2$ paired with $\{i - 1, i\}$.

A direct count confirms that the total chunk size equals $\sum_{x \in A} f_x = |L|$ and every vertex degree is at most $\Delta$, producing a simple $F \in \cD_v^{(k)}(\Delta, d)$ with $e(F)/(v - 1) = \frac{\Delta}{k} + \frac{\beta'}{k(v - 1)} > \frac{\Delta}{k}$. Since $\beta_\infty = d$ for $d < \Delta \le 2 d$, $\beta_\infty = 3 d - \Delta$ for $k \ge 4$ and $2 d < \Delta < 3 d$, and $3 d - \Delta = d - 1 \ge \gcd(2 d + 1, 3)$ for $k = 3, \Delta = 2 d + 1, d \ge 2$, both~(eq:exceedance) and the $k = 3$ equivalence follow. \qed

### Proof of Theorem~(thm:structured
)

\noindent\textup{(1)} *$k$-partite $k$-graphs.*
Let $F$ be $k$-partite with $\Delta(F) \le \Delta$ and part sizes $a_1 \le \dots \le a_k$ ($v = \sum a_j \ge 2$). If $a_1 = 0$, then $e(F) = 0$. If $a_k > a_1 \ge 1$, then $v - 1 \ge k a_1$ and $e(F) \le \Delta a_1$, giving $e(F)/(v - 1) \le \Delta / k < \frac{\Delta(s_0 + 1)}{k(s_0 + 1) - 1}$.

If $a_1 = \dots = a_k = s \ge 1$ ($v = k s$), then $e(F) \le \min(s^k, \Delta s)$. For $1 \le s \le s_0$, the ratio $g(s) \coloneqq s^k / (k s - 1)$ increases strictly since $g(s + 1)/g(s) \ge (1 + k/s)\frac{k s - 1}{k s + k - 1} > 1$ ($k \ge 3$), giving at most $g(s_0)$; for $s \ge s_0 + 1$, $\frac{\Delta s}{k s - 1}$ decreases strictly, giving at most $\frac{\Delta(s_0 + 1)}{k(s_0 + 1) - 1}$.

For attainment of~(eq:lambda-kpart), $F_0 \coloneqq K_{s_0, \dots, s_0}^{(k)}$ attains $g(s_0)$ with $\Delta(F_0) = s_0^{k - 1} \le \Delta$. On $\{1, \dots, k\} \times \ZZ_{s_0 + 1}$, choosing any $\Delta$ of the $(s_0 + 1)^{k - 1} > \Delta$ edge-disjoint cyclic $1$-factors $M_{\mathbf{c}} = \{\{(1, x), (2, x + c_2), \dots, (k, x + c_k)\} : x \in \ZZ_{s_0 + 1}\}$ ($\mathbf{c} \in \ZZ_{s_0 + 1}^{k - 1}$) forms a $\Delta$-regular $k$-partite $F_1$ attaining $\frac{\Delta(s_0 + 1)}{k(s_0 + 1) - 1}$. Taking $F_{\mathrm{part}}^* \in \{F_0, F_1\}$ of larger density yields $1$-balanced attainment, and Theorem~(thm:rainbow-master) together with the $k$-partite $F_{\mathrm{part}}^*$-factor lower bound closes the threshold.

\medskip
\noindent\textup{(2)} *Linear and high-Berge-girth $k$-graphs.*
Put $v_* \coloneqq (k - 1)\Delta + 1$. Any linear $k$-graph $F$ with $\Delta(F) \le \Delta$ and $v \ge 2$ satisfies $e(F) \le \binom{v}{2} / \binom{k}{2}$, so $e(F)/(v - 1) \le \frac{v}{k(k - 1)} \le \frac{v_*}{k(k - 1)}$ for $v \le v_*$, while $e(F)/(v - 1) \le \frac{\Delta v}{k(v - 1)} \le \frac{v_*}{k(k - 1)}$ for $v \ge v_*$ (strictly when $v \neq v_*$).

Choosing a prime $q \ge \max(k, \Delta)$, the affine-line $k$-graph $F_{\mathrm{aff}}$ on $\{0, \dots, k - 1\} \times \FF_q$ with edges $e_{a, b} = \{(j, a + j b) : 0 \le j < k\}$ ($a \in \FF_q$, $0 \le b < \Delta$) is linear and $\Delta$-regular, giving $\lambda_{\mathrm{lin}}(k, \Delta) \ge \frac{\Delta q}{k q - 1} = \frac{\Delta}{k} + \eta$ ($\eta > 0$). This proves~(eq:lambda-lin), restricts maximizers to $v \le 1 + \frac{\Delta}{k \eta} = k q$, forces finite $1$-balanced attainment by some $F_{\mathrm{lin}}^*$, and shows that equality $\lambda_{\mathrm{lin}}(k, \Delta) = \frac{v_*}{k(k - 1)}$ holds if and only if $F_{\mathrm{lin}}^*$ is a Steiner system $S(2, k, v_*)$. Theorem~(thm:rainbow-master) and the linear $F_{\mathrm{lin}}^*$-factor lower bound pin the linear threshold.

For Berge girth $g(H) \ge g_0$ ($\Delta \ge 2$), any $F \subseteq H$ ($v(F) \ge 2$) either has $B(F)$ acyclic (so $k e(F) \le v(F) + e(F) - 1$, giving $e(F)/(v(F) - 1) \le \frac{1}{k - 1} < \frac{\Delta}{k}$) or contains a Berge cycle of length at least $g_0$ (so $v(F) \ge g_0$ and $e(F)/(v(F) - 1) \le \frac{\Delta}{k}\frac{g_0}{g_0 - 1}$). Taking $g_0 \ge \max(2, \lceil \frac{2 k}{\Delta \varepsilon} \rceil)$ gives $1/\lambda \ge k/\Delta - \varepsilon/2$, so Theorem~(thm:rainbow-master) at $(\lambda, \varepsilon/2)$ establishes universality at $p(n) \ge \min(1, n^{-k/\Delta + \varepsilon})$.

Conversely, put $g_0' \coloneqq \max(g_0, 3)$ and $N \coloneqq k \lfloor n / k \rfloor \ge 2 k g_0'$, and sample $\Delta$ independent uniformly random perfect $k$-matchings $M_1, \dots, M_\Delta$ on $[N]$. Any labelled Berge $L$-cycle ($2 \le L < g_0'$, using $s_a$ edges from $M_a$) forces $s_a$ disjoint vertex pairs in $M_a$ and occurs with probability at most
\begin{equation}
  \prod_{a = 1}^\Delta \prod_{r = 1}^{s_a} \frac{k - 1}{N - (r - 1) k - 1} \le \left(\frac{2(k - 1)}{N}\right)^L.
\end{equation}
Summing~(eq:berge-cycle-prob) over all labelled cycles yields expected short-cycle count at most $C \coloneqq \sum_{L = 2}^{g_0' - 1} (2(k - 1)\Delta)^L$. Deleting one edge from every Berge cycle of length less than $g_0'$ (removing parallel edges as $2$-cycles) and adjoining $n - N < k$ isolated vertices yields a simple $n$-vertex $k$-graph $H_n$ with $\Delta(H_n) \le \Delta$, $g(H_n) \ge g_0$, and $e(H_n) \ge \frac{\Delta}{k} n - (\Delta + C)$, for which the first moment over $n!$ bijections gives $\PP(H_n \subseteq G^{(k)}(n, p)) \le e n^{k + 1 + k C / \Delta} e^{-n} = o(1)$ for every $p \le n^{-k/\Delta}$.

\medskip
\noindent\textup{(3)} *Incidence-planar $k$-graphs and $k$-uniform $2$-spheres.*
Every simple planar bipartite graph $G$ on at least $3$ vertices satisfies $|E(G)| \le 2|V(G)| - 4$ (by Euler's formula $|V_i| - |E_i| + f_i = 2$ and $4 f_i \le 2|E_i|$ on cyclic components, summed across components). Placing one vertex inside each chosen $k$-cycle face shows that every $k$-face planar hypergraph (and every $k$-uniform $2$-sphere) is incidence-planar. Applying $|E(B(F))| \le 2|V(B(F))| - 4$ when $e(F) \ge 2$ (and $v(F) \ge k$ when $e(F) = 1$) gives $(k - 2) e(F) \le 2 v(F) - 4$ and $m_1(H) < \frac{2}{k - 2}$, so Theorem~(thm:rainbow-master) yields simultaneous rainbow universality at $p(n) \ge \min(1, n^{-(k - 2)/2 + \varepsilon})$.

Conversely, start from the stacked-triangle prism $T_L$ ($L \ge 2$) on vertices $v_{j, r}$ ($0 \le j < L$, $r \in \ZZ_3$) with $6 L - 4$ triangular faces: the two end caps $C_0, C_{L - 1}$ and the annulus triangles $\{v_{j, r}, v_{j, r + 1}, v_{j + 1, r + 1}\}$ and $\{v_{j, r}, v_{j + 1, r}, v_{j + 1, r + 1}\}$ ($0 \le j \le L - 2$). Under the proper $3$-colouring $\operatorname{col}(v_{j, r}) = (j + r) \bmod 3$, every triangle has a unique $\{0, 1\}$-edge ($3 L - 2$ edges in total) and $\Delta(T_L) \le 6$. Subdividing each $\{0, 1\}$-edge by $k - 3$ degree-$2$ vertices produces a $k$-uniform $2$-sphere $H_{L, k}$ with $V_{L, k} = 3(k - 2) L - 2 k + 6$ vertices, $e(H_{L, k}) = 6 L - 4 = \frac{2 V_{L, k} - 4}{k - 2}$ faces, and $\Delta(H_{L, k}) \le 6$.

For any $n \ge 4 k$, padding the largest $H_{L, k}$ with $V_{L, k} \le n$ by fewer than $3(k - 2)$ isolated vertices yields a $k$-face planar $H_n$ with $\Delta(H_n) \le 6$ and $e(H_n) \ge \frac{2}{k - 2} n - 8$, defeating every $p \le n^{-(k - 2)/2}$.

Finally, for any admissible $n \ge 30 k$ ($L \ge 10$) with $\frac{k - 2}{\gcd(k - 2, 2)} \mid (n - 2)$, we adjust $V_{L, k}$ to hit $n$ exactly. When $k$ is odd, we split $0 \le t \le 2$ cap $\{0, 1\}$-edges $u v$ of $T_L$ before subdivision: each split inserts a degree-$4$ vertex $w$ on $u v$ joined to both opposite colour-$2$ vertices and replaces $u v$ in the subdivided edge set by both half-edges $u w$ and $v w$, so every triangle still has a unique edge subdivided by $k - 3$ vertices, adding $1 + (k - 3) = k - 2$ vertices and $2$ faces while keeping $\Delta \le 7$. When $k$ is even, we bisect $0 \le t \le 5$ vertex-disjoint annulus $k$-gons of $H_{L, k}$ in annuli $0, 2, 4, 6, 8$ by $(k/2 - 1)$-vertex chord-paths, adding $(k - 2)/2$ vertices and $1$ face per bisection while keeping $\Delta \le 7$. In both parities this constructs an exact spanning $k$-uniform $2$-sphere $S_n^{(k)}$ with $\Delta(S_n^{(k)}) \le 7$ and $e(S_n^{(k)}) = \frac{2 n - 4}{k - 2}$, for which the first moment over $n!$ bijections gives $\PP(S_n^{(k)} \subseteq G^{(k)}(n, p)) \le e n^3 e^{-n} = o(1)$ for every $p \le n^{-(k - 2)/2}$. \qed

## Verification and Acknowledgments

The language models Gemini 4 Carbon and Gemini 4 Neon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the uncoloured spanning $1$-density universality corollary (Corollary~(cor:uncoloured-master) for $k \ge 3$, $\Delta \ge 2$, $\lambda \ge 1$, and $p(n) \ge n^{-1/\lambda+\varepsilon}$), together with Theorem~(thm:cover-prob) and the uncoloured versions of Propositions~(prop:lemmaA) and~(prop:lemmaB), is archived at <https://doi.org/10.5281/zenodo.25365181>. The formalization is independently verified and registered in the Palomar Registry (`PALOMAR-2026-12-19-000298`, <https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000298&version=1>).

## References

- **[AlonFuredi1992]** N.~Alon and Z.~F\"uredi,
*Spanning subgraphs of random graphs*,
Graphs Combin.\ **8** (1992), no.~1, 91--94, [doi:10.1007/BF01271712](https://doi.org/10.1007/BF01271712).

- **[CamposCheng2026]** M.~Campos and X.~Cheng,
*Containers meets Park--Pham*,
preprint, [arXiv:2612.07914](https://arxiv.org/abs/2612.07914), 2026.

- **[CMMR2026]** M.~Campos, P.~Morris, R.~Morris, and O.~Riordan,
*Universality in random graphs via containers*,
preprint, [arXiv:2612.11595](https://arxiv.org/abs/2612.11595), 2026.

- **[CamposSamotij2026]** M.~Campos and W.~Samotij,
*Towards an optimal hypergraph container lemma*,
Combinatorica **46** (2026), 24.

- **[DKRR2015]** D.~Dellamonica Jr., Y.~Kohayakawa, V.~R\"odl, and A.~Ruci\'nski,
*An improved upper bound on the density of universal random graphs*,
Random Structures \& Algorithms **46** (2015), no.~2, 274--299.

- **[ErdosSpencer1991]** P.~Erd\H{o}s and J.~H.~Spencer,
*Lopsided Lov\'asz local lemma and Latin transversals*,
Discrete Appl.\ Math.\ **30** (1991), no.~2--3, 151--154.

- **[FerberNenadov2018]** A.~Ferber and R.~Nenadov,
*Spanning universality in random graphs*,
Random Structures \& Algorithms **53** (2018), no.~4, 604--637.

- **[KahnKalai2007]** J.~Kahn and G.~Kalai,
*Thresholds and expectation thresholds*,
Combin.\ Probab.\ Comput.\ **16** (2007), no.~3, 495--502.

- **[Le2026Graphs]** L.~V.~H.~Le,
*A $\delta$-Free Cover-Probability Inequality and Spanning $1$-Density Universality in Random Graphs*,
earlier version titled *A $\delta$-Free Polylogarithmic Cover-Probability Inequality and $1$-Density Universality in Random Graphs and Hypergraphs*,
Zenodo [doi:10.5281/zenodo.25362255](https://doi.org/10.5281/zenodo.25362255), Hexagon~2612.04122, 2026.

- **[LuSzekely2007]** L.~Lu and L.~A.~Sz\'ekely,
*Using Lov\'asz Local Lemma in the space of random injections*,
Electron.\ J.\ Combin.\ **14** (2007), no.~1, \#R63, 13~pp.

- **[ParczykPerson2016]** O.~Parczyk and Y.~Person,
*Spanning structures and universality in sparse hypergraphs*,
Random Structures \& Algorithms **49** (2016), no.~4, 819--844, [arXiv:1504.02243](https://arxiv.org/abs/1504.02243).

- **[ParkPham2024]** J.~Park and H.~T.~Pham,
*A proof of the Kahn--Kalai conjecture*,
J.\ Amer.\ Math.\ Soc.\ **37** (2024), no.~1, 235--243, [arXiv:2203.17207](https://arxiv.org/abs/2203.17207).
