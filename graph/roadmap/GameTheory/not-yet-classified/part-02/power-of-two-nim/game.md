# Normal-play game on a finite heap list

Starting from a finite list of natural heap sizes and a finite or infinite common cap, players
alternate making a positive legal removal from one heap. A player with no move loses. In the
power-of-two variant (`carry` true) the removal becomes the next cap; in the comparison game
(`carry` false) every later turn is unrestricted. All plays terminate by strict token loss.

## Sources

- Larsson and Rubinstein-Salzedo, [arXiv:1509.08527v1](https://arxiv.org/abs/1509.08527v1), 28 September 2015, §8, p. 12.
