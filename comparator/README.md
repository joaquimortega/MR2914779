# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) (`lake comparator`) checks for every theorem of `config.json` that it is stated in
`PercolationDiffusionSolution` exactly as in `PercolationDiffusionChallenge`, with the same definitions, that it uses no axioms beyond `propext`,
`Quot.sound` and `Classical.choice`, and that the Lean kernel accepts it.

| File | Role |
|---|---|
| `../PercolationDiffusionChallenge.lean` | **The self-contained file with the main results**: imports only `Mathlib`, contains the definitions and the 20 main statements with `sorry`. Generated. |
| `../PercolationDiffusionSolution.lean` | Imports the project. Generated. |
| `challenge.json` | The list of the main theorems. |
| `config.json`, `last_run.log` | Configuration (generated) and log of the last run. |

```sh
python3 scripts/make_challenge.py comparator/challenge.json
scripts/lbuild PercolationDiffusionChallenge PercolationDiffusionSolution
scripts/check_constants.sh    # quick comparison of the statements and definitions
scripts/run_comparator.sh     # the full check, with a memory cap
```
