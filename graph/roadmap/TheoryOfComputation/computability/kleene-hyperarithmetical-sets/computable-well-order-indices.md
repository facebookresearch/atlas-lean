# Indices of computable well-orders

Use the standard numbering of binary partial computable functions, writing
$\varphi_e(i,j)$ for the function with index $e$ on the two inputs $i,j$.
For $e$ with $\varphi_e$ total, define $i\le_e j$ to mean
$\varphi_e(i,j)=0$, and put $D_e=\{i\in\mathbb N:i\le_e i\}$.
Let $W$ consist of the indices of total functions for which $\le_e$ is false
outside $D_e\times D_e$ and is a non-strict well-ordering of $D_e$.
The field may be empty or finite. For $e\in W$ let $\|e\|$ be the order type
of $(D_e,\le_e)$. An index for a partial function or an ill-founded order is
not in $W$.

## Sources

- C. Spector, *Recursive Well-Orderings*, Journal of Symbolic Logic 20(2), 151–163 (1955), [publisher's extract](https://doi.org/10.2307/2266902), for the field-subset convention.
- Y. N. Moschovakis, *Hyperarithmetical Sets*, in E. G. Omodeo and A. Policriti (eds.), *Martin Davis on Computability, Computational Logic, and Mathematical Foundations*, Springer, 2017, pp. 187–208. [Author's 9 November 2016 version](https://www.math.ucla.edu/~ynm/papers/hyp.pdf), §3E, the definitions of $\le_f$, $W$, and $\|f\|$ before Lemma 3E.2.
