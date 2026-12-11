# The PCP parameter is constant on a rooted countermodel

Let $P$ be a numerical Post correspondence instance, and let $(\Gamma_P,\varphi_P)$ be its three-variable modal encoding. Let $\mathsf A$ be a class of weakly saturated $\mathrm{FL}_{ew}$-chains with no uniform contraction bound. Suppose a safe $A$-Kripke model $(W,R,e)$, $A\in\mathsf A$, is a directed tree rooted at $u$, satisfies $\Gamma_P$ globally and has $e(u,\varphi_P)<1$. Then $e(v,z)=e(u,z)$ at every $v\in W$.

## Depends on

- [Three-variable modal encoding of a Post correspondence instance](pcp-modal-encoding.md)
- [Global consequence in many-valued Kripke models](global-consequence.md)
- [Classes with no uniform contraction bound](unbounded-noncontractivity.md)
- [Directed many-valued Kripke model](directed-kripke-model.md)

## Proof depends on

None.

## Expansion

Record the elementary step that at a world with a successor, equal box and diamond values for the same variable force that value at every successor. Formulas (1) and (2) then transport the value of $z$ along the finite path from the root.

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §3, Lemma 3.3 and its proof (p. 1588), using the directed trees of §2 (p. 1584).
