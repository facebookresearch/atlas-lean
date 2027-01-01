# Product of representations

Given representations $\delta_X$ and $\delta_Y$, interleave two names by
$\langle p,q\rangle(2n)=p(n)$ and $\langle p,q\rangle(2n+1)=q(n)$. For any sequence $r$,
its even and odd subsequences are respectively $p(n)=r(2n)$ and $q(n)=r(2n+1)$.
The product representation on $X\times Y$ is the partial map

$$
\delta_{X\times Y}(r)=(\delta_X(p),\delta_Y(q)),
$$

whose domain consists of exactly the sequences for which both decoders are defined
on their respective subsequences. In particular this gives the stated pair on
$\langle p,q\rangle$. Surjectivity follows by interleaving a name of each coordinate.

## Related topics

- [Representation of a set](representation-of-a-set.md)
- [Mem prod decode interleave](mem-prod-decode-interleave.md)
- [Product of multivalued problems](product-of-multivalued-problems.md)

## Sources

- [V. Brattka, G. Gherardi and A. Pauly, *Weihrauch Complexity in Computable Analysis*, arXiv:1707.03202v4, 7 December 2018](https://arxiv.org/abs/1707.03202v4): the pairing of names (p. 5) and Definition 2.5, item 1 (p. 6). Published in V. Brattka and P. Hertling (eds.), *Handbook of Computability and Complexity in Analysis*, Springer, 2021, pp. 367–417, [doi:10.1007/978-3-030-59234-9_11](https://doi.org/10.1007/978-3-030-59234-9_11). Locators refer to arXiv v4.
