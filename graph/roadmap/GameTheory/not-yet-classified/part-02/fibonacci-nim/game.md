# Fibonacci Nim position

The starting pair is $(n,r)$: heap size and current limit.
Either player may take a positive $k$ not exceeding either component, leaving $(n-k,2k)$.
Play is normal, so a player with no move loses. The standard initial limit for a fresh heap
is $n-1$; the position here allows any limit, including zero.

## Sources

- U. Larsson and S. Rubinstein-Salzedo, [*Grundy values of Fibonacci nim*](https://arxiv.org/pdf/1410.0332v2), arXiv:1410.0332v2 (19 May 2015), §1, pp. 1–2.
