# Estimates for the Impagliazzo–Rudich oracle construction

The two uses of a random permutation in Wee's proof require different estimates. For the hardness estimate, let $\pi$ permute the $n$-bit strings. The bit to be predicted from uniform $n$-bit strings $y,r$ is $\pi^{-1}(y)\cdot r$, where the dot denotes the inner product modulo two. Lemma 4 bounds prediction by circuits even with forward oracle access to $\pi$.

For the inversion estimate, let $V_\pi(x,y)$ test $\pi(x)=y$ and let $Z$ be the oracle that always answers zero. Lemma 2 compares a machine's outputs with $V_\pi$ and with $Z$ on the same uniform input. Remark 1 addresses the allowed query length. Remark 2 retains the PSPACE oracle on both sides: it permits uniform preimage sampling for the machine using $Z$. Lemma 3 transfers inversion success between functions that agree on a large fraction of inputs.

A breakdown of this proof should separate the hard-bit estimate (Lemmas 1 and 4) from the machine-agreement and preimage-sampling estimates (Lemmas 2 and 3 and Remarks 1 and 2), and track the choice of permutations for which the estimates hold together.

## Depends on

- [Permutation verification in the Impagliazzo–Rudich oracle](permutation-verification-oracle.md)
- [Inner product modulo 2](../goldreich-levin-theorem/xor-dot.md)

## Proof depends on

None.

## Sources

- H. Wee, *Finding Pessiland*, TCC 2006, §2.2, Lemma 1, and §3, Construction 1, Lemmas 2–4 and Remarks 1–2. Wee credits Gennaro–Trevisan and Goldreich–Levin for the hard-bit estimate, and Lin–Trevisan–Wee for the preimage-sampling lemma. <https://www.cs.columbia.edu/~hoeteck/pubs/pessiland-tcc06.pdf>
