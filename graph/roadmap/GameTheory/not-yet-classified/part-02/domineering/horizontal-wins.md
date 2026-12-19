# A forced win for Horizontal in Domineering

Fix a finite rectangle of height $h$ and width $w$, both nonnegative integers, a set of free
cells, and the next player (true for Horizontal, false for Vertical). The players alternate.
Horizontal covers two free cells consecutive in one row; Vertical covers two consecutive in one
column. Covered cells are unavailable thereafter. The player unable to place a domino loses.
On Horizontal's turn, a forced win requires a legal placement leaving a win against Vertical.
On Vertical's turn, every legal placement must leave Horizontal a win. After each placement
both covered cells are removed and play passes to the opponent.

## Sources

- G. C. Drummond-Cole, [arXiv:1305.3257v2](https://arxiv.org/pdf/1305.3257v2), 15 May 2013, §1, p. 1; published in *INTEGERS* 14 (2014), G3. This predicate describes wins, not game values.
