# Young-Levenglick characterization of Kemeny's rule

Kemeny's rule, which selects the rankings minimizing total pairwise disagreement with the voters, is, across candidate sets, the unique ranking correspondence that is neutral, consistent across electorates, Condorcet and locally independent and that returns the weak majority rankings for two candidates.

**Setting.** Let $A$ be finite with $m=|A|\ge 2$ and profiles $\mathbf{n}\in\mathbb{Z}_{\ge 0}^{\mathcal{L}(A)}\setminus\{0\}$. A ranking correspondence $F$ assigns to each profile a nonempty subset of $\mathcal{L}(A)$. For $a\neq b$ let $n_{ab}$ be the number of voters ranking $a$ above $b$. The Kendall distance $d(L,\sigma)$ is the number of pairs ordered differently by $L$ and $\sigma$.

**Definition (Kemeny rule).**

$$
K(\mathbf{n})=\arg\min_{L\in\mathcal{L}(A)}\sum_{\sigma}n_\sigma\, d(L,\sigma)=\arg\max_{L\in\mathcal{L}(A)}\sum_{a\,L\,b} n_{ab}.
$$

**Axioms.** Neutrality: relabeling alternatives relabels the output. Consistency: if $F(\mathbf{n})\cap F(\mathbf{n}')\neq\emptyset$ then $F(\mathbf{n}+\mathbf{n}')=F(\mathbf{n})\cap F(\mathbf{n}')$. Condorcet: whenever the strict majority relation of $\mathbf{n}$ ($a$ over $b$ iff $n_{ab}>n_{ba}$) is a linear order $L$, then $F(\mathbf{n})=\{L\}$.

**Theorem (Young and Levenglick 1978).** Across candidate sets, Kemeny's rule is characterized by neutrality, consistency and the Condorcet principle with local independence: binary elections return exactly the weak majority rankings, and on a consecutive block of a chosen ranking the possible restrictions, keeping the order outside the block fixed, are exactly the chosen rankings for that block's restricted profile.

**Conventions.** Ties ($n_{ab}=n_{ba}$, possible for an even number of voters) may make $K(\mathbf{n})$ contain several rankings. The top elements of rankings in $K(\mathbf{n})$ give a Condorcet-consistent choice rule.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Verify that $K$ satisfies the axioms: its objective is additive over profiles, which gives consistency.
- Using consistency, reduce any profile to sums of elementary two-voter and cyclic profiles on which the Condorcet axiom and neutrality pin down the output.
- Show that any rule with these axioms, local independence and the weak majority condition for two candidates included, agrees with $K$ on these building blocks and hence everywhere.

## Sources

- Young, H. P., Levenglick, A. (1978). [A Consistent Extension of Condorcet's Election Principle](https://doi.org/10.1137/0135023). SIAM Journal on Applied Mathematics 35, 285-300.
