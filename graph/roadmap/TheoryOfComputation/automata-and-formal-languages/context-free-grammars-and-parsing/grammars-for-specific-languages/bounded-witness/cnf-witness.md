# Word certificates after a bounded number of rounds

Given a production list over
terminals $T$ and nonterminals $N$ with decidable equality on $N$, round zero assigns no word.
Each later round keeps old words and tries the productions in list order for every remaining
left-hand side. An empty output supplies the empty word; a terminal supplies its singleton;
two nonterminals supply the concatenation of their previous words if both exist. Other
right-hand sides supply nothing. Neither alphabet needs an enumeration for this computation.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The iteration producing a candidate word for each nonterminal is defined here.
