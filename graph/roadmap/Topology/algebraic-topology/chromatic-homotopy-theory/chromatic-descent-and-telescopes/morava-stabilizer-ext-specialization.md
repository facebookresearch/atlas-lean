# Specializing Morava stabilizer Ext at v_n = 1

**Proposition (Ravenel, 6.2.1).** Fix a prime $p$ and an integer $n\ge1$, write $q=p^n$, and put $K(n)_*=\mathbb{F}_p[v_n^{\pm1}]$ with $|v_n|=2(q-1)$. Let $\Sigma(n)=K(n)_*\otimes_{BP_*}BP_*BP\otimes_{BP_*}K(n)_*$ be the base change of the Brown–Peterson cooperation algebra along the map that kills $p$ and every $v_j$ with $j\ne n$ and sends $v_n$ to $v_n$. Make $\mathbb{F}_p$ a $K(n)_*$-algebra by sending $v_n$ to $1$, and put $S(n)=\Sigma(n)\otimes_{K(n)_*}\mathbb{F}_p$. For a graded left $\Sigma(n)$-comodule $M$, write $\overline M=M\otimes_{K(n)_*}\mathbb{F}_p$ with the induced left $S(n)$-coaction. For each cohomological degree $s\ge0$ there is an isomorphism

$$
\operatorname{Ext}_{\Sigma(n)}^s(K(n)_*,M)\otimes_{K(n)_*}\mathbb{F}_p
\cong \operatorname{Ext}_{S(n)}^s(\mathbb{F}_p,\overline M),
$$

with internal degrees taken modulo $2(q-1)$ after specialization.

## Depends on

- [Presentation of the graded Morava stabilizer algebra](morava-stabilizer-algebra-presentation.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 6, §6.2, Proposition 6.2.1, p. 194.
