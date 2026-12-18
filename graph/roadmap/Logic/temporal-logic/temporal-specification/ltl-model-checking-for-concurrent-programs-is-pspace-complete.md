# Model checking LTL for concurrent programs is PSPACE-complete

**Lemma (Dimitrova, Finkbeiner, Kovács, Rabe and Seidl).** The model checking problem for [linear temporal logic](../linear-temporal-logic/formula.md) on [concurrent programs](concurrent-programs-with-interleaving-semantics.md) is [PSPACE](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)-complete, both in the size of the formula and in the size of the transition systems.

## Depends on

- [Concurrent programs with interleaving semantics](concurrent-programs-with-interleaving-semantics.md)
- [Formulas of linear temporal logic](../linear-temporal-logic/formula.md)
- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Satisfiability, validity and model checking of LTL are PSPACE-complete](../../../TheoryOfComputation/completeness-other-classes/satisfiability-and-model-checking-for-linear-tem/ltl-pspace-complete.md)

## Remarks

The source's claims beyond the statement above. Kupferman, Vardi and Wolper prove that CTL and CTL* model checking for concurrent programs is PSPACE-complete both in combined complexity and in program complexity (Section 6, Theorems 6.1 and 6.2, pp. 47–49 of the ORBi copy; cited as Theorem 2, p. 10, of Dimitrova et al.).

## Sources

- R. Dimitrova, B. Finkbeiner, M. Kovács, M. N. Rabe and H. Seidl, "Model Checking Information Flow in Reactive Systems", in *Verification, Model Checking, and Abstract Interpretation (VMCAI 2012)*, Lecture Notes in Computer Science 7148, Springer, 2012, pp. 169–185, doi:[10.1007/978-3-642-27940-9_12](https://doi.org/10.1007/978-3-642-27940-9_12); read in the accepted post-peer-review copy at White Rose Research Online, <https://eprints.whiterose.ac.uk/156479/7/vmcai12.pdf> (whose page numbers are used): Section 3.3, Theorem 2 and Lemma 1 (pp. 10–11).
- O. Kupferman, M. Y. Vardi and P. Wolper, "An Automata-Theoretic Approach to Branching-Time Model Checking", *Journal of the ACM* 47(2), 2000, pp. 312–360, doi:[10.1145/333979.333987](https://doi.org/10.1145/333979.333987); read in the repository copy at ORBi (dated 23 August 1999), <https://orbi.uliege.be/bitstream/2268/30712/2/KVW-JACM2000.pdf> (whose page numbers are used): Section 6, Theorems 6.1 and 6.2 (pp. 47–49).
