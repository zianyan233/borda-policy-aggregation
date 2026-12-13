# Verification record

## Formal argument

The pinned toolchain is Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The four proof modules and the probe file comprise 564 lines. All were compiled sequentially with warnings treated as errors. The [31 recorded axiom reports](verification/axioms.txt) use only `propext`, `Classical.choice` and `Quot.sound`.

| File | Checked claims |
| --- | --- |
| [Rank.lean](lean/Rank.lean) | Explicit piecewise cubic, slope inequality, private-coordinate cost, edge envelope and equality cases |
| [Cut.lean](lean/Cut.lean) | Affinity in one coordinate, endpoint rounding over a finite set, existence of a maximum cut, half-edge lower bound |
| [Threshold.lean](lean/Threshold.lean) | Decode any feasible point to a cut, encode any cut, exact optimum and endpoint rigidity, the two inequalities for approximation transfer |
| [Occupancy.lean](lean/Occupancy.lean) | Convert nonnegative two-action rows of common positive mass to and from the cube, express the agents' score using the rows and prove the threshold equivalence |
| [Probes.lean](lean/Probes.lean) | Axiom queries for the above results |

The final interface is `BordaCut.Network.rows_threshold`. For any real threshold $t$ and common row mass $c>0$, there exists a row table with score at least $7m/3+t/2$ if and only if there is a cut of size at least $t$. The paper specializes $c$ to $1/s$.

The formalization starts with the clipped-cubic rank formula, the two linear reward expressions per orientation, and the row-sum constraints. The proofs that uniform transitions give these rows, that normalized intrinsic volume induces this rank, and that the reduction is polynomial in bit complexity are in the [paper](paper/main.pdf). The external Max Cut hardness theorems are references, not Lean assumptions or imported complexity axioms.

## Exact computational checks

- [geometry.py](verification/geometry.py): integrate clipped square sections with exact rational arithmetic, compare 597 CDF values, and check the edge inequality on 28,561 four-coordinate grid policies. Exactly four attain the unpenalized envelope.
- [graphs.py](verification/graphs.py): reconstruct the rewards for all 1,094 simple labeled graphs with at least one edge on two through five vertices. Compare every cut with its policy (33,804 cases), verify the original occupancy rows and scores for 1,094 rational policies, and test 55,040 roundings. These include the complete ternary policy grids for graphs with at most three vertices and binary grids for four vertices with at most three edges.
- The expected outputs are [geometry.json](verification/geometry.json) and [graphs.json](verification/graphs.json); the scripts use [model.py](verification/model.py) and the Python 3 standard library. Finite checks are not substitutes for universal proofs.

## Reproduction and review

Run `bash verification/replay.sh --python` for the two exact checks. For both Python and Lean, provision the pinned dependencies with `(cd lean && lake exe cache get)`, then run `bash verification/replay.sh` at the project root. Temporary proof objects are built in dependency order. The script compares the exact outputs and all 31 reports with the recorded files. An existing pinned dependency path can instead be supplied through `LEAN_PATH` with `--local`.

A separate review checked the original objective and the reduction, compared the formal statements with the proof, and reran the exact scripts. Its additional tests used a different piecewise formula on 104,976 edge policies and all 1,023 nonempty labeled five-vertex graphs. This review did not include a second independent Lean compilation. The checked Lean sources and verification scripts are unchanged.

## Release 1.0.0, second candidate

This candidate corrects only the optional root-package name in the Lake manifest to match the existing `borda_cut` configuration. The dependency entries, toolchain, Lean source files, exact scripts and recorded axiom outputs are byte-for-byte unchanged. The two Python checks were run again. This metadata edit is **not** a new Lean build.

## Release 1.0.0, third candidate

This revision clarifies the approximation guarantees and the role of the guard, distinguishes the prior concavity condition, and adds the AI disclosure and citation metadata. The Lean files, dependency manifest, verification scripts, expected outputs and 31 stored axiom reports are byte-for-byte identical to the second candidate. The formal record comes from the existing build. No new Lean compilation is claimed. Both exact Python checks were rerun for this revision and matched the stored JSON files byte for byte.
