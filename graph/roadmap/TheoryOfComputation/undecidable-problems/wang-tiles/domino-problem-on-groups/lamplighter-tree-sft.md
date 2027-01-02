# The lamplighter tree SFT

**Definition (Bartholdi and Salo, Section 5.7).** Let $\mathcal L=(\mathbb Z/2)\wr\mathbb Z$, with the standard generators $a$ and $b$ that advance the head one step, without and with toggling the crossed lamp, respectively. Put $C_0=(\mathbb Z/3)^2$. Use the shift $(g\cdot w)(h)=w(hg)$, conjugate by index inversion to the usual left shift. The tree subshift of finite type $W\subseteq C_0^{\mathcal L}$ consists of the colorings for which, for every $v\in\mathcal L$, the colors on the ordered tetrahedron $(v,av,b^{-1}av,bv)$ are

$$
((t,u),(t,u),(t,u+1),(t+1,u))
$$

for some $(t,u)\in C_0$, or the tuple obtained by interchanging the first and third entries and simultaneously interchanging the second and fourth entries. This second orientation reads the same tetrahedron from its other bottom vertex. All color coordinates are taken modulo $3$.

## Depends on

- [Lamplighter group](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/lamplighter.md)
- [Subshifts of finite type on a finitely generated group](../../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/subshifts-of-finite-type-on-groups.md)

## Sources

- Laurent Bartholdi and Ville Salo, "Shifts on the lamplighter group", *Transactions of the American Mathematical Society* (2026), doi:[10.1090/tran/9765](https://doi.org/10.1090/tran/9765); arXiv:2402.14508v1, Section 5.7, p. 25 (tetrahedron rule and both orientations).
