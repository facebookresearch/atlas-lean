# Closed subfields and continuous endomorphisms of ℂ

If a subfield of $\mathbb C$ is closed in the usual topology, it is either the embedded copy of $\mathbb R$ or all of $\mathbb C$.

## Idea

A closed subfield contains the limits of convergent sequences of rationals, hence every real number. If it contains even one nonreal element, subtracting the real part and rescaling by a nonzero real number produces the imaginary unit.

## Statements

- [Classification of the closed subfields of the complex numbers (`Complex.subfield_eq_of_closed`)](classification-of-the-closed-subfields-of-the-co.md)

## In Mathlib

- [A uniformly continuous ring map from a complex subfield to the complex numbers is inclusion or conjugate inclusion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/Complex.lean#L56 "Complex.uniformContinuous_ringHom_eq_id_or_conj")
