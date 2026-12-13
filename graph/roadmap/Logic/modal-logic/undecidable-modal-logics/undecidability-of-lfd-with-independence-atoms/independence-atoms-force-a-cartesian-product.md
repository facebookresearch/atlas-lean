# Global independence atoms force the values of three variables to form a full Cartesian product

Let $\mathbf{M} = (M, A)$ be a [dependence model](../logic-of-functional-dependence.md) and let $x$, $y$, $z$ be distinct variables. Write $\mathsf{A}\varphi$ for $\mathbb{D}_\varnothing\varphi$, the universal modality; $I_x y$ and $I_{\{x, y\}} z$ for the independence atoms $I_{\{x\}}\{y\}$ and $I_{\{x, y\}}\{z\}$; and $\mathrm{Val}(u) = \{s(u) : s \in A\}$ for the set of values of a variable $u$. If the formula

$$
\mathsf{A}(I_x y \wedge I_{\{x, y\}} z)
$$

is true at some assignment in $A$, then for all $d \in \mathrm{Val}(x)$, $e \in \mathrm{Val}(y)$ and $f \in \mathrm{Val}(z)$ there is an assignment $w \in A$ with $w(x) = d$, $w(y) = e$ and $w(z) = f$. That is, $\{(s(x), s(y), s(z)) : s \in A\} = \mathrm{Val}(x) \times \mathrm{Val}(y) \times \mathrm{Val}(z)$.

## Remarks

The source introduces the formula "$\mathsf{A}(I_x y \wedge I_{\{x,y\}} z)$, where $\mathsf{A}$ is the universal modality, available in LFD." and states: "Let us show that every model of this formula is a full Cartesian product. Suppose that $x$ takes value $d$ at some assignment in $\mathbf{M}$, $y$ can take $e$, and $z$ can take $f$." Its argument ends: "But since also $I_{\{x,y\}} z$ holds everywhere, there must also be an assignment $u$ with $u(x) = d$, $u(y) = e$, $u(z) = f$." (p. 982). It defines "$\mathsf{A}\varphi := \mathbb{D}_\emptyset\varphi$ (universal modality)" (p. 954) and writes "when either $X$ or $Y$ are singletons, notation simplifies to $I_X y$, $I_x y$, etc." (p. 981).

## Depends on

- [Logic of functional dependence](../logic-of-functional-dependence.md)

## Proof depends on

- [Realize modal empty](../realize-modal-empty.md)

## Sources

- A. Baltag and J. van Benthem, "A simple logic of functional dependence", *Journal of Philosophical Logic* 50(5):939–1005, 2021, [doi:10.1007/s10992-020-09588-z](https://doi.org/10.1007/s10992-020-09588-z); read in the publisher's open-access copy, with its page numbers: Section 3.1, p. 954 (abbreviation (a)), and Section 6.3, pp. 981–982 (Definitions 6.7 and 6.8 and the proof of Theorem 6.10).
