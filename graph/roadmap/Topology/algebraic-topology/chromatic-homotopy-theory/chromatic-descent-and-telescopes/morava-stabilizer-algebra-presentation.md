# Presentation of the graded Morava stabilizer algebra

**Corollary (Ravenel, 6.1.16).** Fix a prime $p$ and an integer $n\ge 1$, put $q=p^n$, and let $K(n)_*=\mathbb{F}_p[v_n^{\pm1}]$ with $|v_n|=2(q-1)$. Use the coefficient map $BP_*\to K(n)_*$ from the Brown–Peterson coefficient ring that kills $p$ and every $v_j$ with $j\ne n$ and sends $v_n$ to $v_n$. Write $BP_*BP$ for the Brown–Peterson cooperation algebra and put $\Sigma(n)=K(n)_*\otimes_{BP_*}BP_*BP\otimes_{BP_*}K(n)_*$. Its graded algebra presentation is

$$
\Sigma(n)=K(n)_*[t_1,t_2,\ldots]/(v_n t_k^q-v_n^{p^k}t_k:k>0),
\qquad |t_k|=2(p^k-1).
$$

Here $t_k$ is the image of the corresponding cooperation generator, and the coproduct is inherited from $BP_*BP$. At $v_n=1$ the relations become $t_k^q=t_k$, giving $S(n)=\mathbb{F}_p[t_1,t_2,\ldots]/(t_k^q-t_k:k>0)$ with the displayed generator degrees read modulo $2(q-1)$.

## Depends on

- [Brown–Peterson cooperations](../../complex-oriented-cohomology/bp-cooperations.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 6, Corollary 6.1.16 and the opening of §6.2, p. 194.
