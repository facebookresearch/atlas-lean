# Koenigsmann's $\Delta_{a,b}$: the places where $H_{a,b}$ does not split

For
$a, b \in \mathbb{Q}$, the set of places of $\mathbb{Q}$, modelled as `WithTop Nat.Primes` with `⊤`
the infinite place, at which the quaternion algebra $H_{a,b}$ does not split: a prime $p$ belongs
to it when $p \in$ `Rat.quaternionRamifiedPrimes a b`, that is, `ℍ[ℚ_[p],a,b]` is not isomorphic
to $M_2(\mathbb{Q}_p)$, and `⊤` belongs to it when `ℍ[ℝ,a,b]` is not isomorphic to
$M_2(\mathbb{R})$.

The source takes $a, b \in \mathbb{Q}^\times$; the definition makes sense for all $a, b$.

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Definition 4, pp. 3–4: "Let $\mathbb{P}$ be the set of rational primes and let $\mathbb{Q}_\infty := \mathbb{R}$. For $a, b \in \mathbb{Q}^\times$, let … $\Delta_{a,b} := \{p \in \mathbb{P} \cup \{\infty\} \mid H_{a,b} \otimes \mathbb{Q}_p \not\cong M_2(\mathbb{Q}_p)\}$ the set of primes (including $\infty$) where $H_{a,b}$ does not split locally".
