# Winning Statistics

The data and defining laws of i-sequences and winning statistics, for a finite parity game
with positive priorities and a natural number $n$.

An i-sequence (`iSequence`, with law `iSequence_law`) selects $2^i$ strictly increasing visit
times along a legal finite or infinite play (a `PrefixPlay`), that is, an order embedding of
$\{0, \dots, 2^i - 1\}$ into the play's visit times, such that between each two successive
selected times the closed interval of visits has an attained maximum priority of the player's
parity (remainder $0$ modulo $2$ for Eve, $1$ for Adam). Eve is the even player and Adam the odd
one.

Records (`WinRecord`) have slots $0, \dots, \ell$, each holding $0$ (empty) or a priority of the
game (`WinRecord.entry_valid`); $\ell$ is `recordTop`, the least index with $2^{\ell} > 2n$
(`level_spec`). The record starts empty (`WinRecord.initial`); at a visit to a position of
positive priority $b$, the largest eligible slot $i$ receives $b$, lower slots are cleared and
higher slots kept (`WinRecord.update`, `update_entry_of_eligible`): rule (a) applies when the
slot is empty or holds the opponent's parity, $b$ has the player's parity, and every lower slot
holds a positive priority of the player's parity; rule (b) applies when the slot holds a
positive priority below $b$. With no eligible slot the record is unchanged, so it changes only if
$b$ has the player's parity or exceeds a positive entry. The player is declared the winner once
the top slot is nonzero (`declared`, which `declared_law` equates with `WinRecord.DeclaredWin`).
Adam's laws are Eve's with even and odd exchanged. Histories start from the initial record
(`history_zero`), process every visit in order while the top slot is empty (that is, while no
win is declared), and hold terminal records fixed (`history_step`).
