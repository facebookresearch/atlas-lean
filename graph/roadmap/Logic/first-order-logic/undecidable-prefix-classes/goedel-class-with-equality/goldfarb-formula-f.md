# Goldfarb's formula F with a zero and a successor relation

Goldfarb's formula $F$ is the first-order sentence $\forall x\, \forall y\, \exists z_0\, H$ with equality, without constant and function symbols, over the unary relation symbol $Z$ and the binary relation symbols $S$, $P_1$, $P_2$, $Q$, $N$, $R_1$ and $R_2$, where $H$ conjoins the eleven clauses (1)–(11) displayed below, in which $x$, $y$ and $z_0$ are free and $z$, $w$ and $u$ are bound where shown:

$$
\begin{aligned}
&(1)\quad Zx \wedge Zy \to x = y,\\
&(2)\quad Zz_0 \wedge \neg Sz_0x \wedge \textstyle\bigwedge_{\delta = 1, 2} (P_\delta x z_0 \wedge P_\delta x y \to y = z_0),\\
&(3)\quad \exists z\, Szx,\\
&(4)\quad \neg Zx \wedge x \neq y \to \exists z\, (Sxz \wedge \neg Syz),\\
&(5)\quad \exists z\, [Nxz \wedge (Qxy \to Qzy) \wedge (R_1xy \to R_1zy) \wedge (R_2xy \to R_2zy)],\\
&(6)\quad Nxy \to \exists z\, (P_2xz \wedge P_2yz),\\
&(7)\quad Nxy \to \exists w\, \exists u\, (P_1xw \wedge Suw \wedge P_1yu),\\
&(8)\quad Sxy \to \exists z\, (Qzx \wedge P_2zy \wedge P_1zz_0),\\
&(9)\quad Qxy \to \exists z\, (P_1xz \wedge (Syz \to P_2xz)),\\
&(10)\quad \textstyle\bigwedge_{\delta = 1, 2} [P_\delta xy \wedge \neg Zy \to \exists z\, \exists w\, (R_\delta zx \wedge P_2zw \wedge P_1zz_0 \wedge Syw)],\\
&(11)\quad \textstyle\bigwedge_{\delta = 1, 2} [R_\delta xy \to \exists z\, \exists w\, (P_1xz \wedge Swz \wedge (P_\delta yw \to P_2xz))].
\end{aligned}
$$

Here $\bigwedge_{\delta = 1, 2}$ is the conjunction of the instances for $\delta = 1$ and $\delta = 2$, an atom such as $Sxy$ says that $x$ bears $S$ to $y$, and $\wedge$ binds more tightly than $\to$.

## Remarks

Goldfarb defines $F$ as a prenex form of $\forall x \forall y \exists z_0 H$, with $H$ the conjunction of clauses (1)–(11) (§2, p. 1240), and names its letters, the monadic $Z$ and the dyadic $S$, $P_1$, $P_2$, $Q$, $N$, $R_1$ and $R_2$, on p. 1239. The page takes $F$ to be the sentence $\forall x\, \forall y\, \exists z_0\, H$ itself rather than one of its prenex forms.

The source's claims beyond the statement above. Goldfarb explains that $F$ is built so that each of its models has exactly one element $\mathbf 0$ satisfying $Z$, exactly one element $\mathbf 1$ bearing $S$ to $\mathbf 0$, exactly one element $\mathbf 2$ bearing $S$ to $\mathbf 1$, and so on without end, so that $Z$ plays the role of being zero and $S$ that of the successor relation (pp. 1239–1240).

## Depends on

None.

## Proof depends on

None.

## Sources

- W. D. Goldfarb, "The unsolvability of the Gödel class with identity", *The Journal of Symbolic Logic* 49(4):1237–1252, 1984, doi:[10.2307/2274274](https://doi.org/10.2307/2274274), read in the copy in Harvard University's DASH repository (a scan of the published article, with its page numbers): §2, pp. 1239–1240.
- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2), read in the authors' copy at <https://web.eecs.umich.edu/~gurevich/Books/00.pdf>, whose printed page numbers are used: the axioms Z0–Z3, S1, S2, N1–N3, S0.1, S0.2, Si.1 and Si.2 of the formula NUM in Section 4.3.1, pp. 164–167, the same conditions with Goldfarb's clause (2) split into Z0, Z2 and Z3, $S_0$, $S_1$ and $S_2$ for $Q$, $R_1$ and $R_2$, and some existential quantifiers nested differently.
