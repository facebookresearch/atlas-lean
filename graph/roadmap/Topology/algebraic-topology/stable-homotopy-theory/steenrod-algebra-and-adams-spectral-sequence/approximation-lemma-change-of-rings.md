# Approximation lemma comparing Ext over A(n) and A(r)

Let $p$ be a prime. Let $n \ge 0$ and $r \ge n$ be integers. Let $f_n(s)$ be a nondecreasing function defined for $s \ge 0$. Put $q = 2p - 2$. Let $N$ be an $A(r)_*$-comodule of the kind considered in Ravenel, Section 3.4, before Lemma 3.4.9. Suppose that for every $s \ge 0$ and $t \in \mathbb{Z}$, the comodule Ext group $\operatorname{Ext}^{s,t}_{A(n)_*}(\mathbb{Z}/(p), N) = 0$ whenever $t - s < f_n(s)$. Then for $s \ge 1$ and $t - s < p^n q + f_n(s - 1)$, $\operatorname{Ext}^{s,t}_{A(n)_*}(\mathbb{Z}/(p), N) \cong \operatorname{Ext}^{s,t}_{A(r)_*}(\mathbb{Z}/(p), N)$, and for $s \ge 0$ and $t - s = p^n q + f_n(s)$, the map from the former to the latter is onto.

## Depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)

## Proof depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)

## Expansion

- Define the quotient Hopf algebras $A(n)_*$ of the dual Steenrod algebra (Ravenel, Section 3.1).
- Define the class of $A(r)_*$-comodules $N$ to which Lemma 3.4.9 applies (Ravenel, Section 3.4, before Lemma 3.4.9).
- Prove that $\operatorname{Ext}_{A(r)_*}(\mathbb{Z}/(p), A(r)_* \square_{A(n)_*} N) \cong \operatorname{Ext}_{A(n)_*}(\mathbb{Z}/(p), N)$ (Ravenel, Appendix 1, A1.1.18).
- Prove that the cokernel $C$ of the monomorphism $N \to A(r)_* \square_{A(n)_*} N$ induced by the comodule structure map is $A(0)_*$-free and $(p^n q - 1)$-connected (used without proof in Ravenel, Section 3.4, proof of Lemma 3.4.9, p. 89).

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 3, Section 3.4, Approximation Lemma 3.4.9, p. 89.
