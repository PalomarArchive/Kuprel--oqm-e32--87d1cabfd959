module

public import E32.Main

/-!
# Solution: monogamy of the squared negativity for three parties (OQM E32)

The theorem `E32.negativityMonogamy` of `Challenge.lean` is proved in `E32/Main.lean`, from the
definitions of `E32/Defs.lean`, which are those of `Challenge.lean`. Comparator checks that the two
statements and the definitions they use agree, and that the proof uses no axioms other than
`propext`, `Quot.sound` and `Classical.choice`.
-/
