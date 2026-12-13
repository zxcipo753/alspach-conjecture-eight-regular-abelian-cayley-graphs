module

public import Alspach8Reg.BandCheck
public import Alspach8Reg.FiveSeeds
public import Alspach8Reg.SeamSeeds
public import Alspach8Reg.SquareSeeds

@[expose] public section

namespace Alspach8Reg.Grid

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem grow_4_4_0 (n : ℕ) : Solved (4 + 2 * n) 4 0 (by omega) (by omega) :=
  checked_band (by omega : 2 ≤ 4) (by omega : 3 ≤ 4) 0 seed_4_4_0_table
    543015550101034512223133514445550010403512223311
    543021221001354054554334
    (by rfl) (by rfl) (by decide)
    (by unfold rowTest Fits; decide)
    (by unfold bandTest Fits; decide) n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem grow_4_4_2 (n : ℕ) : Solved (4 + 2 * n) 4 2 (by omega) (by omega) :=
  checked_band (by omega : 2 ≤ 4) (by omega : 3 ≤ 4) 2 seed_4_4_2_table
    305422210400144542223334543045550044403512223311
    305422210110403555543443
    (by rfl) (by rfl) (by decide)
    (by unfold rowTest Fits; decide)
    (by unfold bandTest Fits; decide) n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem grow_4_3_1 (n : ℕ) : Solved (3 + 2 * n) 4 1 (by omega) (by omega) :=
  checked_band (by omega : 2 ≤ 3) (by omega : 3 ≤ 4) 1 seed_4_3_1_table
    54054554004540045550044400512223311
    54022121133005455454400
    (by rfl) (by rfl) (by decide)
    (by unfold rowTest Fits; decide)
    (by unfold bandTest Fits; decide) n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem grow_4_3_3 (n : ℕ) : Solved (3 + 2 * n) 4 3 (by omega) (by omega) :=
  checked_band (by omega : 2 ≤ 3) (by omega : 3 ≤ 4) 3 seed_4_3_3_table
    400512223311540045550044400512223311
    400512223311540045550044
    (by rfl) (by rfl) (by decide)
    (by unfold rowTest Fits; decide)
    (by unfold bandTest Fits; decide) n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem grow_5_3_1 (n : ℕ) : Solved (3 + 2 * n) 5 1 (by omega) (by omega) :=
  checked_band (by omega : 2 ≤ 3) (by omega : 3 ≤ 5) 1 seed_5_3_1_table
    54005455540044540004555500444400051222233111
    54002212211331005405545544004
    (by rfl) (by rfl) (by decide)
    (by unfold rowTest Fits; decide)
    (by unfold bandTest Fits; decide) n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem grow_5_3_2 (n : ℕ) : Solved (3 + 2 * n) 5 2 (by omega) (by omega) :=
  checked_band (by omega : 2 ≤ 3) (by omega : 3 ≤ 5) 2 seed_5_3_2_table
    305135424543400553212155400040411351222233311
    305132224244400303515551511133
    (by rfl) (by rfl) (by decide)
    (by unfold rowTest Fits; decide)
    (by unfold bandTest Fits; decide) n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem grow_5_3_0 (n : ℕ) : Solved (3 + 2 * n) 5 0 (by omega) (by omega) :=
  checked_band (by omega : 2 ≤ 3) (by omega : 3 ≤ 5) 0 seed_5_3_0_table
    540302122213313054142212131333405251221233131
    540302122213311054305455540044
    (by rfl) (by rfl) (by decide)
    (by unfold rowTest Fits; decide)
    (by unfold bandTest Fits; decide) n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem grow_5_3_3 (n : ℕ) : Solved (3 + 2 * n) 5 3 (by omega) (by omega) :=
  checked_band (by omega : 2 ≤ 3) (by omega : 3 ≤ 5) 3 seed_5_3_3_table
    300545454543400525404515500004441051222233311
    300542222101110400355555434443
    (by rfl) (by rfl) (by decide)
    (by unfold rowTest Fits; decide)
    (by unfold bandTest Fits; decide) n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem grow_5_3_4 (n : ℕ) : Solved (3 + 2 * n) 5 4 (by omega) (by omega) :=
  checked_band (by omega : 2 ≤ 3) (by omega : 3 ≤ 5) 4 seed_5_3_4_table
    400051222233111540004555500444400051222233111
    400051222233111540004555500444
    (by rfl) (by rfl) (by decide)
    (by unfold rowTest Fits; decide)
    (by unfold bandTest Fits; decide) n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem grow_5_4_0 (n : ℕ) : Solved (4 + 2 * n) 5 0 (by omega) (by omega) :=
  checked_band (by omega : 2 ≤ 4) (by omega : 3 ≤ 5) 0 seed_5_4_0_table
    543004555500044441051222233331541404555500404403051222233111
    543002122210011354005455543344
    (by rfl) (by rfl) (by decide)
    (by unfold rowTest Fits; decide)
    (by unfold bandTest Fits; decide) n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem grow_5_4_1 (n : ℕ) : Solved (4 + 2 * n) 5 1 (by omega) (by omega) :=
  checked_band (by omega : 2 ≤ 4) (by omega : 3 ≤ 5) 1 seed_5_4_1_table
    54002212211331005402221211133000542222131113400051222233111
    54002212211331005405545544004
    (by rfl) (by rfl) (by decide)
    (by unfold rowTest Fits; decide)
    (by unfold bandTest Fits; decide) n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem grow_5_4_2 (n : ℕ) : Solved (4 + 2 * n) 5 2 (by omega) (by omega) :=
  checked_band (by omega : 2 ≤ 4) (by omega : 3 ≤ 5) 2 seed_5_4_2_table
    5405545544004054005455540044540004555500444400051222233111
    5402221211133000545554544400
    (by rfl) (by rfl) (by decide)
    (by unfold rowTest Fits; decide)
    (by unfold bandTest Fits; decide) n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem grow_5_4_3 (n : ℕ) : Solved (4 + 2 * n) 5 3 (by omega) (by omega) :=
  checked_band (by omega : 2 ≤ 4) (by omega : 3 ≤ 5) 3 seed_5_4_3_table
    542222131113400051222233111540004555500444400051222233111
    542222131113400055555404440
    (by rfl) (by rfl) (by decide)
    (by unfold rowTest Fits; decide)
    (by unfold bandTest Fits; decide) n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem grow_5_4_4 (n : ℕ) : Solved (4 + 2 * n) 5 4 (by omega) (by omega) :=
  checked_band (by omega : 2 ≤ 4) (by omega : 3 ≤ 5) 4 seed_5_4_4_table
    433051222200131541432121210000352542212101310403351222233111
    433051222200111543034555533444
    (by rfl) (by rfl) (by decide)
    (by unfold rowTest Fits; decide)
    (by unfold bandTest Fits; decide) n

end Alspach8Reg.Grid
