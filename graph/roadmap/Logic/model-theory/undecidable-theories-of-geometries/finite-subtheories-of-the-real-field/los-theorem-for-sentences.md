# Łoś's theorem for first-order sentences

Let $L$ be a first-order language with equality, let $\alpha$ be an index type, let $(M_a)_{a \in \alpha}$ be a family of nonempty $L$-structures, and let $u$ be an ultrafilter on $\alpha$. Write $\prod_{a \in \alpha} M_a / u$ for the ultraproduct of the family $(M_a)_{a \in \alpha}$ modulo $u$. For every first-order $L$-sentence $\varphi$,

$$
\prod_{a \in \alpha} M_a / u \models \varphi \quad\Longleftrightarrow\quad \{a \in \alpha : M_a \models \varphi\} \in u.
$$

Every factor $M_a$ is assumed nonempty.

## Sources

- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`FirstOrder.Language.Ultraproduct.sentence_realize`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Ultraproducts.lean#L154-L158 "FirstOrder.Language.Ultraproduct.sentence_realize"), with the ultraproduct structure at [`FirstOrder.Language.Ultraproduct.structure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Ultraproducts.lean#L74-L75 "FirstOrder.Language.Ultraproduct.structure").
- L. van den Dries and C. W. Henson, *Lecture Notes for Mathematics 571, Fall 2016: Model Theory*, University of Illinois at Urbana-Champaign, 2016, <https://www.math.mcgill.ca/atserunyan/Courses/2016F.Math571.MT/Henson--van%20den%20Dries.pdf>: §1, Definition 1.4, p. 5, and Theorem 1.7 and Corollary 1.8, p. 6.
