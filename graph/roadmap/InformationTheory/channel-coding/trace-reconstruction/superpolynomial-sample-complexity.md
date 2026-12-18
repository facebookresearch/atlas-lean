# The polynomial-sample question for trace reconstruction

Fix $q,\delta\in(0,1)$. A *trace* of a word $x\in\{0,1\}^n$ is obtained by deleting each bit of $x$ independently with probability $q$ and concatenating the remaining bits. Let $T(n)$ be the least $T$ for which there is a function $f:(\{0,1\}^{\le n})^T\to\{0,1\}^n$ with $\mathbb P[f(\tilde U^1,\dots,\tilde U^T)=x]\ge1-\delta$ for every $x\in\{0,1\}^n$, where $\tilde U^1,\dots,\tilde U^T$ are independent traces of $x$.

The *polynomial-sample question for trace reconstruction* asks whether $T(n)\le n^C$ for some constant $C$ and all large $n$.

## Remarks

**The source's formulation.** In Section 1, Chase fixes $\delta, q \in (0,1)$ and takes $n$ large, defines for each $x \in \{0,1\}^n$ the probability distribution $\mu_x$ on $\{0,1\}^{\le n}$ by $\mu_x(w) = (1-q)^{|w|}q^{n-|w|}f(w;x)$ where $f(w;x)$ counts the occurrences of $w$ as a subsequence of $x$, and poses the problem of determining the least $T = T(n)$ admitting a map $f : (\{0,1\}^{\le n})^T \to \{0,1\}^n$ with $\mathbb{P}_{\mu_x^T}[f(\tilde{U}^1, \dots, \tilde{U}^T) = x] \ge 1 - \delta$ for every $x \in \{0,1\}^n$. In Section 1, using $p$ for the deletion probability, McGregor, Price and Vorotnikova remark that at $p = 1/3$ it is not clear whether the minimum sample count $m$ depends polylogarithmically, polynomially, or exponentially on $n$. McGregor, Price and Vorotnikova raise the question for $p=1/3$, and Chase poses the problem of determining $T(n)$; the page asks, for each fixed $q$ and $\delta$, whether $T(n)$ is bounded by a polynomial in $n$.

**Known bounds.** By Chase's Theorem 1, for fixed $q, \delta \in (0,1)$ there exists a constant $c = c(q, \delta) > 0$ such that distinguishing two explicit distinct words $x_n \ne y_n$ with probability at least $1 - \delta$ requires at least $cn^{3/2}/\log^7 n$ traces. In the other direction, Chase (*Separating words and trace reconstruction*, Abstract) proves that any unknown binary string $x \in \{0,1\}^n$ can be reconstructed with high probability from $\exp(O(n^{1/5}))$ independently generated traces.

**Unrefereed claims.** An unrefereed preprint by OpenAI (Abstract) claims that exact worst-case reconstruction of a binary word from independent deletion traces requires $n^{\Omega(\log\log n)}$ samples for every fixed deletion probability $q\in(0,1)$, even with unrestricted computation and any fixed positive success probability, which would give a negative answer to the polynomial-sample question for binary trace reconstruction. An unrefereed preprint by Burudgunte, Valiant and Wang (Abstract) claims that trace reconstruction on $n$-bit strings succeeds with a quasipolynomial number of traces for any retention probability $p$ that is at least inverse polylogarithmic in $n$.

## Depends on

- [Binary deletion experiment and trace sample budgets](deletion-experiment.md)

## Related topics

- [Superpolynomial closeness of one-trace laws](one-trace-superpolynomial-closeness.md)
- [A trace-reconstruction lower bound with varying deletion probability](varying-noise-sample-lower-bound.md)

## Sources

- Zachary Chase, "New lower bounds for trace reconstruction", *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques* 57(2) (2021), 627–643, <https://doi.org/10.1214/20-AIHP1089>. The refereed version of the preprint cited next. Locators are those of arXiv:1905.03031v2.
- Zachary Chase, "New lower bounds for trace reconstruction", preprint arXiv:1905.03031v2 (2020), Section 1 and Theorem 1, <https://arxiv.org/abs/1905.03031>.
- Andrew McGregor, Eric Price, Sofya Vorotnikova, "Trace reconstruction revisited", in *Algorithms – ESA 2014*, Lecture Notes in Computer Science 8737 (2014), 689–700, Section 1, <https://doi.org/10.1007/978-3-662-44777-2_57>.
- Zachary Chase, "Separating words and trace reconstruction", in *STOC '21: Proceedings of the 53rd Annual ACM SIGACT Symposium on Theory of Computing* (2021), 21–31, Abstract, <https://doi.org/10.1145/3406325.3451118>.
- OpenAI, "Quantitative lower bounds for trace reconstruction", preprint (24 September 2026), Abstract, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/paper.pdf>. The source is an unrefereed preprint.
- Arnav Burudgunte, Paul Valiant, Hongao Wang, "Quasipolynomial trace reconstruction", preprint arXiv:2607.04073 (2026), Abstract, <https://arxiv.org/abs/2607.04073>. The source is an unrefereed preprint.
