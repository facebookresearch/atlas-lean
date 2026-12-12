# Cai's theorem: a random oracle separates PSPACE from the polynomial hierarchy

Cai proved that relative to almost every oracle, polynomial space strictly contains the polynomial hierarchy, by showing that parity cannot be approximated by small constant-depth circuits on most inputs.

**Theorem (Cai, 1989).** Let $A \subseteq \{0,1\}^*$ be chosen by including each string independently with probability $1/2$. Then with probability $1$ over $A$, $\mathrm{PH}^A \subsetneq \mathrm{PSPACE}^A$. The key lemma: for every constant $d$ there is $\varepsilon > 0$ such that every depth-$d$ circuit of size $2^{n^{\varepsilon}}$ agrees with parity on at most a $1/2 + o(1)$ fraction of $\{0,1\}^n$ for all large $n$.

## Expansion

By the Furst–Saxe–Sipser correspondence, each $\Sigma_k^{p,A}$ oracle machine querying strings of length $n$ yields a depth-$(k+1)$ circuit of size $2^{\mathrm{poly}(n)}$ in the oracle bits. The test language $\{1^n : |A \cap \{0,1\}^n|$ odd$\}$ is in $\mathrm{PSPACE}^A$. Cai proves an average-case switching argument showing that such circuits err on a constant fraction of random oracles, then uses independence across infinitely many lengths and the countability of machines to conclude via a Kolmogorov 0–1 argument.

Key unstated prerequisites needed before this node is ready for formalization:

- Furst–Saxe–Sipser translation from relativized polynomial hierarchy machines to constant-depth circuits.
- Average-case form of the switching lemma for parity.

## Depends on

- [Baker-Gill-Solovay: oracles separate and collapse P vs NP](baker-gill-solovay.md)
- [Bennett–Gill random oracle separation ($\mathrm{P}^A \ne \mathrm{NP}^A$ with probability $1$)](../proof-complexity-and-barrier-frontiers/random-oracle-separation-p-ne-np.md)

## Proof depends on

- [Baker-Gill-Solovay: oracles separate and collapse P vs NP](baker-gill-solovay.md)
- [Bennett–Gill random oracle separation ($\mathrm{P}^A \ne \mathrm{NP}^A$ with probability $1$)](../proof-complexity-and-barrier-frontiers/random-oracle-separation-p-ne-np.md)

## Sources

- J.-Y. Cai, "With probability one, a random oracle separates PSPACE from the polynomial-time hierarchy", Journal of Computer and System Sciences 38(1) (1989), 68–85, [doi:10.1016/0022-0000(89)90033-0](https://doi.org/10.1016/0022-0000%2889%2990033-0) (main theorem, stated in the abstract and Section 1).
