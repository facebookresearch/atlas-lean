# Two Query Red Or NRA

One-register automaton without guessing with initial state `.idle` and accepting state
`.done`. In `.idle` it reads `.red` and `.blue` letters, and on a `.red` letter it may instead
store the letter's atom and move to `.trackA` or `.trackB`. In `.trackA` and `.trackB` it reads
`.red` and `.blue` letters whose atom differs from the stored one. From `.trackA` a `.q1` letter
carrying the stored atom leads to `.gotQ1A`, from which any `.q2` letter leads to `.done`; from
`.trackB` any `.q1` letter leads to `.skipQ1B`, from which a `.q2` letter carrying the stored
atom leads to `.done`.
