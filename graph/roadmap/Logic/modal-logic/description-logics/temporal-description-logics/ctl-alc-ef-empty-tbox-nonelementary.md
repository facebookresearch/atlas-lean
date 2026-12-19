# Eventuality-only branching-time ALC with rigid roles is nonelementary over the empty TBox

**Theorem (Gutiérrez-Basulto, Jung and Schneider, §3, opening paragraph before Theorem 1).** Retain the Boolean and role constructors of $\mathcal{ALC}$ and allow only $\mathsf{EF}$ as a temporal constructor. Then concept satisfiability with rigid roles and an empty TBox has no elementary-time decision algorithm.

Satisfiability asks whether some element of the common domain satisfies the input concept at the root of a temporal interpretation. A rigid role is interpreted by the same binary relation at every world. For a concept $C$, an element satisfies $\mathsf{EF}\,C$ at a world if it satisfies $C$ at some position, possibly the initial one, along some path from that world.

The lower-bound argument in §3 uses the correspondence of this fragment with the product modal logic $\mathbf{S4}\times\mathbf K$ and the nonelementary satisfiability lower bound for that product.

## Depends on

- [Concepts of branching-time ALC and EL](ctl-dl-concept.md)
- [Concept extensions in a branching-time interpretation](ctl-dl-concept-extension.md)
- [Temporal interpretations for branching-time ALC](ctl-dl-interpretation.md)
- [TBox semantics for branching-time description logics](ctl-dl-tbox.md)

## Proof depends on

- [Products and commutators of modal logics](../../undecidable-modal-logics/products-of-modal-logics/products-and-commutators-of-modal-logics.md)

## Sources

- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Temporal Description Logics with Rigid Roles and Restricted TBoxes,” *IJCAI 2015*, pp. 3015–3021, [proceedings PDF](https://ijcai.org/proceedings/2015/0426.pdf), p. 3016 (§1, restriction to existential eventuality; §2, semantics and root satisfiability) and p. 3017 (§3, opening paragraph immediately before Theorem 1, the $\mathbf{S4}\times\mathbf K$ correspondence and lower bound).
