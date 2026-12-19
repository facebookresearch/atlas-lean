# Condorcet voting under candidate control

Condorcet voting elects the Condorcet winner, the candidate who beats every other candidate in a strict pairwise
majority comparison, if there is one, and otherwise has no winner. Its immunity to constructive control by adding
candidates is a separate result and is not part of this node. This node collects the remaining clause.

## Proof depends on

- [Condorcet voting is vulnerable to constructive control by deleting candidates](condorcet-vulnerability-to-constructive-candidate-deletion.md)

## Expansion

The vulnerability theorem records the polynomial-time classification, and [Susceptibility to constructive control by deleting candidates](../voting-rules-and-majority-relations/control-by-adding-or-deleting-candidates/exists-control-by-deleting-candidates.md) supplies the existence of a successful deletion that changes the winner. The remaining proof component is the budget test: for the designated candidate $c$, show that every successful deletion must remove every opponent that $c$ does not beat by strict pairwise majority, and that removing just those opponents suffices.

## Depends on

- [Control by deleting candidates](control-by-deleting-candidates.md)
- [Immunity, susceptibility, vulnerability and resistance to control](immunity-susceptibility-vulnerability-and-resistance-to-control.md)
- [Condorcet Rule](../election-control/condorcet-rule.md)

## Sources

- E. Hemaspaandra, L. A. Hemaspaandra and J. Rothe, *Anyone but him: the complexity of precluding an
  alternative*, Artificial Intelligence 171 (2007); arXiv:cs/0507027, Table 1 (Condorcet: immune to
  constructive control by adding candidates and vulnerable to constructive control by deleting
  candidates, both due to Bartholdi, Tovey and Trick 1992) and Section 3 (the control models).
  <https://arxiv.org/abs/cs/0507027>
