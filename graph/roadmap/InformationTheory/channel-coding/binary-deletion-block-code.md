# Codes for one use of a binary deletion block

Fix a deletion probability $d\in[0,1]$ and an integer block length $n\ge 1$.
A code consists of a nonempty set $\mathcal C\subseteq\{0,1\}^n$ of possible transmitted
words and a decoder $D:\{0,1\}^*\to\mathcal C$. The messages are the codewords themselves.
The decoder is a function on all finite binary strings, including the empty string.

For a word $x\in\mathcal C$, let $Y_x$ be one trace: delete each position of $x$
independently with probability $d$ and concatenate the survivors in their original order.
The decoder sees neither the deletion mask nor placeholders for missing bits.
For an error tolerance $\lambda\in[0,1]$, the code meets the maximal error requirement if

$$
\Pr[D(Y_x)=x]\ge 1-\lambda \qquad\text{for every }x\in\mathcal C.
$$

The probability is over the deletions for that fixed word, not over a choice of message.

## Depends on

- [Binary deletion experiment and trace sample budgets](trace-reconstruction/deletion-experiment.md): only the distribution of one trace is used.

## Proof depends on

None. This is a definition.

## Sources

- M. Cheraghchi and J. Ribeiro, [*An Overview of Capacity Results for Synchronization Channels*](https://arxiv.org/pdf/1910.07199v2), §1, p. 1 and §1.1, p. 2 (deletions); §1.3, pp. 4–5 (words and channel output); §2, Definition 1, p. 5 (codebook, decoder and per-word success requirement).
