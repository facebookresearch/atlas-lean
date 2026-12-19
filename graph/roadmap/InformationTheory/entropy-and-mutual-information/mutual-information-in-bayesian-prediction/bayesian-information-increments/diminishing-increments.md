# Diminishing Bayesian information increments

Let the parameter take values in a finite set.
Given the parameter, let the observations be independent draws from one distribution on a finite
alphabet. Each new observation contributes at most as much information about the parameter as the
previous one. Moreover, $(n+1)I(\theta;X_{n+1}\mid X^n)\le I(\theta;X^{n+1})$. The inequalities
concern actual conditional and ordinary mutual information of the same sampling model.

## Sources

- Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication version of August 16, 2024, §32.1.1, Lemma 32.3, eq. (32.13), p. 606 (finite specialization).
