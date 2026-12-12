# General frames for tense logic

A *general frame* is a triple $\mathbb{F} = (X, R, A)$ of a nonempty set $X$, a binary relation $R$ on $X$ and a set $A$ of subsets of $X$ such that $\varnothing \in A$ and $A$ is closed under complement, finite intersection and finite union in $X$ and under the maps $R[\cdot]$ and $R^{-1}[\cdot]$, where, for $Y \subseteq X$,

$$
R[Y] = \{x \in X : Ryx \text{ for some } y \in Y\}, \qquad R^{-1}[Y] = \{x \in X : Rxy \text{ for some } y \in Y\}.
$$

A *valuation* in $\mathbb{F}$ is a map $V$ from the propositional variables to $A$. It extends to the set $\mathcal{L}_t$ of all formulas of the [tense language](../normal-extensions-of-transitive-tense-logic.md) by $V(\bot) = \varnothing$, $V(\neg\varphi) = X \setminus V(\varphi)$, $V(\varphi \wedge \psi) = V(\varphi) \cap V(\psi)$, $V(\varphi \vee \psi) = V(\varphi) \cup V(\psi)$, $V(\varphi \to \psi) = (X \setminus V(\varphi)) \cup V(\psi)$,

$$
V(\Box\varphi) = X \setminus R^{-1}[X \setminus V(\varphi)], \qquad V(\blacksquare\varphi) = X \setminus R[X \setminus V(\varphi)],
$$

so that $V(\Diamond\varphi) = R^{-1}[V(\varphi)]$, $V(\blacklozenge\varphi) = R[V(\varphi)]$, and $V(\varphi) \in A$ for every formula $\varphi$. A point $x \in X$ satisfies $\varphi$ under $V$ if $x \in V(\varphi)$. A formula $\varphi$ is *valid* in $\mathbb{F}$, written $\mathbb{F} \models \varphi$, if $V(\varphi) = X$ for every valuation $V$ in $\mathbb{F}$; otherwise $\mathbb{F} \not\models \varphi$. A set $\Sigma$ of formulas is valid in $\mathbb{F}$ if each of its members is. A Kripke frame $(X, R)$ is the general frame $(X, R, \mathcal{P}(X))$.

## Remarks

The source states: "A general frame is a triple $\mathbb{F} = (X, R, A)$ where $X$ is a non-empty set, $R$ a binary relation on $X$ and $A$ a subset of $\mathscr{P}(X)$ such that (i) $\varnothing \in A$, and (ii) $A$ is closed under Boolean operations on $\mathscr{P}(X)$, $R[\cdot]$ and $R^{-1}[\cdot]$, where $R[Y] := \{x \in X : \exists y \in Y (Ryx)\}$ and $R^{-1}[Y] := \{x \in X : \exists y \in Y (Rxy)\}$ for all $Y \subseteq X$. A Kripke frame $\mathfrak{F}$ is a general frame of the form $(X, R, \mathscr{P}(X))$ and we simply write $(X, R)$." (p. 191).

The source states: "A model is a pair $\mathfrak{M} = (\mathbb{F}, V)$ where $\mathbb{F} \in \mathsf{GFr}$ and $V : \mathrm{Prop} \to A$ a valuation in $\mathbb{F}$. $V$ is extended to $V : \mathscr{L}_t \to A$ as usual: $V(\blacklozenge\varphi) = R[V(\varphi)]$ and $V(\Box\varphi) := X \setminus R^{-1}[X \setminus V(\varphi)]$. The expressions $\mathfrak{M}, x \models \varphi$, $\mathbb{F}, x \models \varphi$, $\mathbb{F} \models \varphi$ and $\mathbb{F} \models \Sigma$ are defined as usual." (p. 192).

The source states: "For tense logics, we write $\mathscr{L}_t$ for the formal language, $\Box$ for $\Box_0$ and $\blacksquare$ for $\Box_1$." (p. 191).

## Depends on

- [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md)

## Proof depends on

None.

## Sources

- Q. Chen and T. Takahashi, "Most Properties are Undecidable for Transitive Tense Logics", in M. Bílková, M. Gattinger, I. van der Giessen, M. Girlando and Y. Wang (eds.), *Advances in Modal Logic 2026 (AiML 2026)*, Electronic Proceedings in Theoretical Computer Science 447, 2026, pp. 189–202, [doi:10.4204/EPTCS.447.11](https://doi.org/10.4204/EPTCS.447.11); read as [arXiv:2606.31863v1](https://arxiv.org/abs/2606.31863v1), the copy the DOI resolves to, which carries the EPTCS page numbers used here: Section 2.1, pp. 191–192 (general frames, valuations and validity).
