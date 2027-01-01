# An ω-model of WKL₀ without arithmetical comprehension

There is a nonempty family $\mathcal S$ of subsets of the ordinary natural numbers
such that the $\omega$-model with set domain $\mathcal S$ satisfies $\mathsf{WKL}_0$
but not $\mathsf{ACA}_0$. Thus the path required for every infinite tree of bit strings
in the model is available in the model, but some arithmetical comprehension instance
fails there.

## Depends on

- [Structures and satisfaction in second-order arithmetic](models.md)
- [Weak König’s lemma: WKL₀](wkl.md)
- [Arithmetical comprehension: ACA₀](aca.md)

## Proof depends on

- [Characteristic function of a set of naturals](../../../TheoryOfComputation/degrees-and-hierarchies/turing-reducibility/char-fun.md)
- [The computable sets separate RCA₀ from WKL₀](computable-model.md)
- [The Turing jump](../../../TheoryOfComputation/degrees-and-hierarchies/turing-degrees-and-the-turing-jump/jump.md)

## Expansion

Separate the basis argument from the model comparison. The former should account
for the intersection of the set domains of all $\omega$-models of $\mathsf{WKL}_0$;
the latter needs the jump closure of the set domain of an $\omega$-model of
$\mathsf{ACA}_0$. The computable sets alone do not supply the desired model.

## Sources

- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, Definition I.3.2,
  Remarks I.3.4 and I.10.2 (second separation on p. 37), and §I.13, outline of §VIII.2
  (basis theorems and intersection of the models).
