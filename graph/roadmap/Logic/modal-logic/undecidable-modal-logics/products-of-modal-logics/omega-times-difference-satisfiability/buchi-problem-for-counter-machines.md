# The Büchi problem for counter machines

The *Büchi problem* for counter machines asks, given a [counter machine](counter-machines-given-by-labelled-transitions.md) $\mathcal M = (Q, q_{\mathsf{init}}, n, \Delta, H)$ and a state $\ell \in Q - H$, whether $\mathcal M$ has a [reliable computation](reliable-computations-of-a-counter-machine.md) $\langle (q_k, v_k) : k < L\rangle$ in which $\ell$ occurs infinitely often, that is, with $q_k = \ell$ for infinitely many $k < L$. Such a computation is non-terminating ($L = \omega$).

The page assumes that control states are natural numbers, so that a counter machine is a finite object, and that pairs $(\mathcal M, \ell)$ of a counter machine and a state are coded by natural numbers through a coding computable in both directions: the code of a pair is computable from the pair, and from a number one can compute whether it codes a pair with $\ell \in Q - H$ and, if it does, the pair. The problem is then the set of codes of the pairs for which the answer is yes.

## Remarks

The source's claims beyond the statement above. The thesis lists the problem as $\Sigma^1_1$-complete, without a proof, citing R. Alur and T. A. Henzinger, "A really temporal logic", *Journal of the ACM* 41(1):181–204, 1994, doi:10.1145/174644.174651 (its reference [5]) (Section 8.1, p. 106). That paper states: "LEMMA 8 (COMPLEXITY OF 2-COUNTER MACHINES). The problem of deciding if a given nondeterministic 2-counter machine has a recurring computation, is $\Sigma^1_1$-hard." (p. 199, read in a scanned copy of the journal version and checked against the authors' typeset copy), for the machines of [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md).

The thesis fixes no coding of counter machines; the page adds the assumption on the states and the coding.

## Depends on

- [Counter machines given by labelled transitions](counter-machines-given-by-labelled-transitions.md)
- [Reliable computations of a counter machine](reliable-computations-of-a-counter-machine.md)

## Proof depends on

None.

## Sources

- C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016; read in the King's Research Portal copy, <https://kclpure.kcl.ac.uk/ws/portalfiles/portal/51618237/2016_Hampson_Christopher_1154206_ethesis.pdf>, whose printed page numbers are used: Section 8.1, p. 106, the Büchi problem for counter machines.
- R. Alur and T. A. Henzinger, "A really temporal logic", *Journal of the ACM* 41(1):181–204, 1994, doi:10.1145/174644.174651; read in a scanned copy of the journal version, whose page numbers are used, and in the authors' typeset copy: Lemma 8 and its proof, pp. 199–200.
