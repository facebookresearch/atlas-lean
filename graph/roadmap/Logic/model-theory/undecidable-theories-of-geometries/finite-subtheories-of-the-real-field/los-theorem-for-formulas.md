# Łoś's theorem for first-order formulas with parameters

Let $L$ be a first-order language with equality, let $\alpha$ be an index type, let $(M_a)_{a \in \alpha}$ be a family of nonempty $L$-structures, and let $u$ be an ultrafilter on $\alpha$. Write $\prod_{a \in \alpha} M_a / u$ for the ultraproduct of the family $(M_a)_{a \in \alpha}$ modulo $u$, and $[x]$ for the class in it of an element $x \in \prod_{a \in \alpha} M_a$. For every first-order $L$-formula $\varphi$ whose free variables are indexed by a type $\beta$, and every assignment $x : \beta \to \prod_{a \in \alpha} M_a$ of elements of the product to them,

$$
\prod_{a \in \alpha} M_a / u \models \varphi\bigl([x_i]\bigr)_{i \in \beta} \quad\Longleftrightarrow\quad \bigl\{a \in \alpha : M_a \models \varphi\bigl(x_i(a)\bigr)_{i \in \beta}\bigr\} \in u.
$$

Every factor $M_a$ is assumed nonempty.

## Sources

- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`FirstOrder.Language.Ultraproduct.realize_formula_cast`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Ultraproducts.lean#L146-L150 "FirstOrder.Language.Ultraproduct.realize_formula_cast"), with the ultraproduct structure at [`FirstOrder.Language.Ultraproduct.structure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Ultraproducts.lean#L74-L75 "FirstOrder.Language.Ultraproduct.structure").
