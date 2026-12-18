# Capturing polynomial time on a class of structures

Let $\mathcal C$ be a class of structures closed under isomorphism. A [logic](logics-and-capturing-polynomial-time.md) $\mathcal L$ *captures PTIME on $\mathcal C$* if for every finite relational vocabulary $\tau$:

- $(\mathrm{C1})_{\mathcal C}$ for every Boolean query $Q$ on finite $\tau$-structures that is decidable in polynomial time there is $\varphi\in\mathcal L[\tau]$ such that for all $\tau$-structures $\mathfrak A\in\mathcal C$, $\mathfrak A\models_{\mathcal L}\varphi$ iff $\mathfrak A\in Q$; and
- $(\mathrm{C2})_{\mathcal C}$ there is a computable function that associates with every $\mathcal L$-sentence $\varphi\in\mathcal L[\tau]$ a polynomial $p(X)$ and an algorithm $M$ that, given a $\tau$-structure $\mathfrak A\in\mathcal C$ of size $n$, decides whether $\mathfrak A\models_{\mathcal L}\varphi$ in time $p(n)$.

## Depends on

- [Logics and capturing polynomial time](logics-and-capturing-polynomial-time.md)

## Proof depends on

None.

## Sources

- M. Grohe, "The Quest for a Logic Capturing PTIME", *LICS 2008*, pp. 267–271, author copy <https://www.ai.rwth-aachen.de/global/show_document.asp?id=aaaaaaaaabbtbxq>: section "Capturing PTIME on classes of structures" (the conditions $(\mathrm{C1})_{\mathcal C}$ and $(\mathrm{C2})_{\mathcal C}$).
