# Local decision machine with one input track and finitely many work tracks

There are $k$ binary work tapes with a distinct blank, plus a read-only input. The absent track
index means input; a present index chooses a work tape. Inspect the scanned symbols, change
control, write one symbol on each work tape and move each head (absent = stay, false = left,
true = right). Left motion at the origin stays there. A recorded verdict makes the machine
stationary. For finite control this is a fixed finite local directory.

## Sources

- model defined here for Arora–Barak, 8 January 2007 joint draft, §1.2, Claim 1.9 and Remark 1.10, pp. 20–21, <https://theory.cs.princeton.edu/complexity/book.pdf>. We treat a Boolean decision, with a single final output write, rather than an arbitrary output transducer.
