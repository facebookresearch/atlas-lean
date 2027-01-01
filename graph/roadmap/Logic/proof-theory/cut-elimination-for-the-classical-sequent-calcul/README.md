# Cut elimination for the classical sequent calculus

- [A classical sequent calculus for first-order logic with cut](sequent.md)
- [The cut-free sequent calculus for first-order logic](cut-free-sequent.md)
- [Cut elimination for the classical sequent calculus LK](cut-elimination-for-the-classical-sequent-calculus.md)

The sequent calculus of the first two pages is a classical calculus with single-formula succedents and rules for equality. Its left rules act only on the first formula of the context, and one structural rule contains weakening, exchange and contraction on the left. Without the structural rule cut elimination fails: for atomic $p$ the sequent $p, \neg p \Rightarrow \bot$ is derivable with cut but not without ([issue 10491](https://github.com/facebookresearch/atlas-lean/issues/10491)). Gentzen's Hauptsatz for LK is the separate page [cut elimination for the classical sequent calculus LK](cut-elimination-for-the-classical-sequent-calculus.md).
- [The first-order sequent calculus LK](first-order-lk.md)
- [The number of strong inferences in an LK proof](lk-strong-inference-count.md)
- [Removing a final LK cut with a premise proved using only weak rules](lk-final-cut-with-weak-premise.md)
