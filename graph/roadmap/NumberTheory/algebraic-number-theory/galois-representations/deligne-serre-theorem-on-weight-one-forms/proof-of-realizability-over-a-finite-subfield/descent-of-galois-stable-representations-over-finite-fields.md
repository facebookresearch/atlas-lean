# Descent of a Galois-stable semisimple representation over a finite field

Let $k \subseteq k'$ be finite fields, $\Phi$ a group and $\varphi \colon \Phi \to \mathrm{GL}_n(k')$ a semisimple representation.
Suppose that $\varphi$ is isomorphic to $\sigma(\varphi) = \sigma \circ \varphi$ for every automorphism $\sigma$ of $k'$ over $k$. Then
$\varphi$ is realizable over $k$: there is a representation $\rho \colon \Phi \to \mathrm{GL}_n(k)$ such that $\varphi$ is
isomorphic to $\rho$ followed by the inclusion $\mathrm{GL}_n(k) \subseteq \mathrm{GL}_n(k')$.

Deligne and Serre give the reason in one sentence: the Brauer group of a finite field is trivial, so that no Schur index
has to be considered (p. 523). Wiese develops the general theory: for a simple module $V$ over an algebra $A$ over $k$,
with $D = \operatorname{End}_A(V)$, the simple constituents of $V$ over an extension are realizable over every field that splits $D$
and contains the values of their characters (Corollaries 2.5.10–2.5.13); over a finite field $D$ is commutative, because
there is no finite noncommutative division algebra, so the Schur index is $1$ (Corollary 2.5.14 (a)).

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): the proof of Lemme 6.13, p. 523 ("cela provient de ce que le groupe de Brauer d'un corps fini est trivial, et qu'il
  n'y a donc pas « d'indice de Schur » à considérer").
- G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, Sommersemester 2008, version of
  13 February 2012, <https://math.uni.lu/~wiese/notes/GalRep.pdf>: §2.5, Corollaries 2.5.10–2.5.13 and Corollary 2.5.14 (a), p. 40 ("For (a) we use that there is no finite
  non-commutative division algebra").
