# Order-invariant fixed-point logic satisfies (C1) and (C2'')

The logic [$\mathrm{OFP}$](order-invariant-fixed-point-logic.md) is a [logic](logics-and-capturing-polynomial-time.md) satisfying (C1) and (C2'') of the [conditions for capturing polynomial time](weaker-conditions-for-capturing-polynomial-time.md).

## Depends on

- [Order-invariant fixed-point logic](order-invariant-fixed-point-logic.md)
- [Logics and capturing polynomial time](logics-and-capturing-polynomial-time.md)
- [Weaker conditions for capturing polynomial time](weaker-conditions-for-capturing-polynomial-time.md)

## Proof depends on

- [Immerman–Vardi theorem](immerman-vardi-theorem/immerman-vardi.md)
- [Logics on finite structures as query languages](finite-model-theory/logics-on-finite-structures-as-query-languages.md)

## Remarks

The source's claims beyond the statement above. The open status is the source's, as of its LICS 2008 version: "Remarkably, it is still an open question whether the logic OFP satisfies (C2) or (C2')." (Grohe, section "Logics capturing PTIME".)

## Expansion

The page is not ready because the proof is only outlined in the source: $\mathrm{OFP}$ satisfies (L1) and (L2) because $\mathrm{FP}$ does, satisfies (C1) by the Immerman–Vardi theorem, and satisfies (C2'') by it as well, the key argument being that if a sentence of $\mathrm{FP}[\tau\cup\{\le_\tau\}]$ is not order invariant, then there are only finitely many $\tau$-structures $\mathfrak A$ with $\mathfrak A\models_{\mathrm{OFP}}\varphi$. The linked Immerman–Vardi page states the theorem for finite ordered graphs only, whereas this argument needs arbitrary vocabularies with an order. The expansion needs a page for fixed-point logic on finite structures, a general-vocabulary form of the Immerman–Vardi theorem, and a page with the details of this argument.

## Sources

- M. Grohe, "The Quest for a Logic Capturing PTIME", *LICS 2008*, pp. 267–271, author copy <https://www.ai.rwth-aachen.de/global/show_document.asp?id=aaaaaaaaabbtbxq>: the example after the condition (C2'') in the section "Logics capturing PTIME", credited there to Gurevich [28] and to Nash, Remmel and Vianu [43].
