# Non-commutative Balog–Szemerédi–Gowers theorem

In any multiplicative group $G$, a finite set $A$ with large multiplicative energy $E_\times(A) \ge |A|^3 / K$ contains a polynomial-density subset $A'$ covered by polynomially many translates of an approximate subgroup.

There exist absolute constants $C_1, C_2 > 0$ such that the following holds for every group $G$, every finite nonempty subset $A \subseteq G$, and every real parameter $K \ge 1$. Write the multiplicative energy of $A$ as

$$E_\times(A) = |\{(a_1, a_2, a_3, a_4) \in A^4 : a_1 a_2 = a_3 a_4\}|.$$

If $E_\times(A) \ge |A|^3 / K$, then there exists a finite symmetric $C_1 K^{C_1}$-approximate subgroup $H \subseteq G$ (meaning $H^{-1} = H$ and $H \cdot H$ is covered by at most $C_1 K^{C_1}$ left translates of $H$) such that

$$|H| \le C_2 K^{C_2} |A|$$

and some left translate $g H$ ($g \in G$) intersects $A$ in at least $C_2^{-1} K^{-C_2} |A|$ elements. In particular, the approximate subgroup $H$ obeys the iterated product bound $|H \cdot H \cdot H| \le (C_1 K^{C_1})^2 |H|$.

This non-commutative extension of Balog–Szemerédi–Gowers and Ruzsa's triangle calculus enables converting slow $\ell^2$-norm decay of $\mu * \mu$ on $\mathrm{SL}_2(\mathbb{F}_p)$ into a genuine approximate subgroup.

*Formalization note.* In the Lean, the covering set is explicit: there is a finite set $X$ with $X^{-1}=X$, $X \subseteq H \cdot H$, $|X| \le C_1 K^{C_1}$ and $H \cdot H \subseteq X \cdot H$, and the constants $C_1, C_2$ are positive natural numbers. The Lean does not state the iterated product bound $|H \cdot H \cdot H| \le (C_1 K^{C_1})^2 |H|$. It also does not state the application to $\ell^2$ decay of $\mu*\mu$ on $\mathrm{SL}_2(\mathbb F_p)$.

## Sources

- T. Tao, *Product set estimates for non-commutative groups*, Combinatorica 28(5) (2008), 547–594, Theorem 5.4, [DOI: 10.1007/s00493-008-2271-7](https://doi.org/10.1007/s00493-008-2271-7).
