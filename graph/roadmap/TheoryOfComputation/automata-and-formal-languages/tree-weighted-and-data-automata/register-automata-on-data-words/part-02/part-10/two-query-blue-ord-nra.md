# Two Query Blue Ord NRA

Two-register automaton without guessing with initial state `.idle` and accepting state
`.done`. In `.idle` it reads `.red` and `.blue` letters, and on a `.blue` letter it may instead
store the letter's atom in register $0$ and move to `.waitB`. In `.waitB` it reads `.red` and
`.blue` letters whose atom differs from register $0$, and on such a `.blue` letter it may
instead store the atom in register $1$ and move to `.trackBoth`. In `.trackBoth` it reads `.red`
and `.blue` letters whose atom differs from both registers; a `.q1` letter carrying the atom of
register $0$ leads to `.gotQ1`, from which a `.q2` letter carrying the atom of register $1$
leads to `.done`.
