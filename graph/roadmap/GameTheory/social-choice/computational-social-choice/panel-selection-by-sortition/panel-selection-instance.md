# Panel selection instances and probability allocations

A *panel selection instance* consists of a finite pool $N$ of $n$ people, a panel size $k$, a finite set of *features*, with $N_f \subseteq N$ the set of people having feature $f$ (for example "female" or "older than 65"; in practice the features are the values of feature categories such as gender or age group), and for each feature $f$ a lower quota $\ell_f$ and an upper quota $u_f$. A *panel* is a set $P \subseteq N$ with $|P| = k$ that is *quota-compliant*: for every feature $f$, $|P \cap N_f|$ lies in $[\ell_f, u_f]$. An instance is required to have at least one panel. A *selection algorithm* outputs a random panel; its *output distribution* on an instance is the distribution of that panel, and the *selection probability* of $i \in N$ is the probability that $i$ belongs to it. The map $i \mapsto$ (selection probability of $i$) is the *probability allocation*. A *fairness measure* assigns to each instance a function from its probability allocations to $\mathbb{R} \cup \{-\infty\}$, and an algorithm is *optimal* for it if on every instance its probability allocation scores, under that instance's function, at least as high as that of any other algorithm. The *leximin* order compares two probability allocations by sorting each in increasing order and comparing the sorted vectors lexicographically; a leximin-optimal allocation first maximizes the smallest selection probability, then the second smallest, and so on.

## Depends on

None.

## Proof depends on

None; this page states definitions, which have no proof.

## Sources

- B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for selecting citizens' assemblies", *Nature* 596 (2021), 548–552, <https://doi.org/10.1038/s41586-021-03788-6> (open access Version of Record). Section "Algorithmic framework", "Definitions" (panels, output distribution, selection probability, probability allocation, fairness measure, optimality) and "Deployable selection algorithm" (leximin); Supplementary Information, Section 2 (the formal model, including the restriction to instances with at least one panel and fairness measures valued in $\mathbb{R} \cup \{-\infty\}$) and Section 9 (fairness measures).
