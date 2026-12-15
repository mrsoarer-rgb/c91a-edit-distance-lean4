/-
  PalomarChallenge.lean
  Standalone zero-Mathlib Lean 4.35.0 formal challenge specifying the 14 target
  theorems for the binary edit-distance lower bound (C_91a):

      C_91a  >  2729 / 10000  =  0.2729.

  Companion Zenodo archive: https://doi.org/10.5281/zenodo.25249430
-/
module

@[expose] public section

namespace C91aBoundsCore

structure Q where
  n : Int
  d : Int
  deriving Repr, DecidableEq

namespace Q

def ofInt (k : Int) : Q := ⟨k, 1⟩
def add (a b : Q) : Q := ⟨a.n * b.d + b.n * a.d, a.d * b.d⟩
def sub (a b : Q) : Q := ⟨a.n * b.d - b.n * a.d, a.d * b.d⟩
def mul (a b : Q) : Q := ⟨a.n * b.n, a.d * b.d⟩
def div (a b : Q) : Q :=
  if b.n < 0 then ⟨-(a.n * b.d), a.d * (-b.n)⟩ else ⟨a.n * b.d, a.d * b.n⟩

def ltB (a b : Q) : Bool := decide (0 < a.d ∧ 0 < b.d ∧ a.n * b.d < b.n * a.d)
def leB (a b : Q) : Bool := decide (0 < a.d ∧ 0 < b.d ∧ a.n * b.d ≤ b.n * a.d)

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩

end Q

inductive Op where
  | diag : Op
  | del  : Op
  | ins  : Op
  deriving DecidableEq, Repr

def Op.rank : Op → Nat | .diag => 0 | .del => 1 | .ins => 2
def Op.xStep : Op → Nat | .diag => 1 | .del => 1 | .ins => 0
def Op.yStep : Op → Nat | .diag => 1 | .del => 0 | .ins => 1

def xLen : List Op → Nat
  | [] => 0
  | o :: w => o.xStep + xLen w

def yLen : List Op → Nat
  | [] => 0
  | o :: w => o.yStep + yLen w

def countDel : List Op → Nat
  | [] => 0
  | .del :: w => 1 + countDel w
  | _ :: w => countDel w

def countIns : List Op → Nat
  | [] => 0
  | .ins :: w => 1 + countIns w
  | _ :: w => countIns w

theorem eq_of_prefix_same_xy (u s : List Op)
    (hx : xLen u = xLen (u ++ s)) (hy : yLen u = yLen (u ++ s)) : s = [] := by
  sorry

inductive LexLt : List Op → List Op → Prop where
  | nil_cons (o : Op) (v : List Op) : LexLt [] (o :: v)
  | head {a b : Op} (u v : List Op) (h : a.rank < b.rank) : LexLt (a :: u) (b :: v)
  | tail (a : Op) {u v : List Op} (h : LexLt u v) : LexLt (a :: u) (a :: v)

theorem lexLt_append_right {u v : List Op} (q : List Op)
    (hx : xLen u = xLen v) (hy : yLen u = yLen v) (h : LexLt u v) :
    LexLt (u ++ q) (v ++ q) := by
  sorry

theorem lexLt_subsegment_replace (p q : List Op) {u v : List Op}
    (hx : xLen u = xLen v) (hy : yLen u = yLen v) (h : LexLt u v) :
    LexLt (p ++ u ++ q) (p ++ v ++ q) := by
  sorry

theorem xLen_add_ins_eq_yLen_add_del (w : List Op) :
    xLen w + countIns w = yLen w + countDel w := by
  sorry

theorem countDel_eq_countIns_of_same_len {w : List Op} (h : xLen w = yLen w) :
    countDel w = countIns w := by
  sorry

def spin (b : Bool) : Int := if b then -1 else 1

def spinProd : List Bool → Int
  | [] => 1
  | b :: bs => spin b * spinProd bs

theorem spinProd_map_not_even (bs : List Bool) :
    spinProd (bs.map (!·)) = (if bs.length % 2 = 0 then spinProd bs else - spinProd bs) := by
  sorry

theorem even_walsh_complement_invariant (bs : List Bool) (heven : bs.length % 2 = 0) :
    spinProd (bs.map (!·)) = spinProd bs := by
  sorry

theorem isolated_bit_zero_sum (rest : Int) :
    spin false * rest + spin true * rest = 0 := by
  sorry

theorem completed_score_transition_identities (A q r mm e : Int) :
    let c := A - q
    ((c + (q - r) + mm - e) + r = A + mm - e)
    ∧ ((c + 1 - e) + (q + 1) = A + 2 - e)
    ∧ ((c + (q + 1) - e) + 1 = A + 2 - e)
    ∧ ((c + (q - r)) + r = A)
    ∧ ((c + (q - r - 1) + mm - 1) + r = A + mm - 2) := by
  sorry

def scoreLe (c1 o1 c2 o2 : Int) : Prop :=
  c1 < c2 ∨ (c1 = c2 ∧ o1 ≤ o2)

theorem pending_dominance_exact (A o mm e : Int)
    (hA : 0 ≤ A) (ho : o = -1 ∨ o = 1) (hsurv : A = 0 → o = 1) :
    scoreLe (mm - e) (-1) (A + mm - e) o
    ∧ scoreLe (2 - e) 1 (A + 2 - e) o
    ∧ scoreLe (2 - e) (-1) (A + 2 - e) o := by
  sorry

def geomCleared (num D : Int) : Nat → Int
  | 0 => 0
  | k + 1 => geomCleared num D k * D + num ^ k

theorem geomCleared_telescoping (num D : Int) (N : Nat) :
    (D - num) * geomCleared num D N = D ^ N - num ^ N := by
  sorry

theorem atanh_tail_denom_domination (N k : Nat) :
    0 < 2 * N + 1 ∧ 2 * N + 1 ≤ 2 * (N + k) + 1 := by
  sorry

def cert_a : Q := ⟨2729, 10000⟩
def cert_x : Q := ⟨1103671, 1000000⟩
def cert_t : Q := ⟨485346419, 1000000000⟩
def prior_a : Q := ⟨265988, 1000000⟩

def ratLogPosLower4 (x : Q) : Q :=
  let u := (x - Q.ofInt 1) / (x + Q.ofInt 1)
  let u2 := u * u
  let s := ⟨1, 7⟩
  let s := ⟨1, 5⟩ + u2 * s
  let s := ⟨1, 3⟩ + u2 * s
  let s := Q.ofInt 1 + u2 * s
  Q.ofInt 2 * u * s

def ratNegLogUpper8 (t : Q) : Q :=
  let v := (Q.ofInt 1 - t) / (Q.ofInt 1 + t)
  let v2 := v * v
  let tail := Q.ofInt 1 / (Q.ofInt 17 * (Q.ofInt 1 - v2))
  let s := ⟨1, 15⟩ + v2 * tail
  let s := ⟨1, 13⟩ + v2 * s
  let s := ⟨1, 11⟩ + v2 * s
  let s := ⟨1, 9⟩ + v2 * s
  let s := ⟨1, 7⟩ + v2 * s
  let s := ⟨1, 5⟩ + v2 * s
  let s := ⟨1, 3⟩ + v2 * s
  let s := Q.ofInt 1 + v2 * s
  Q.ofInt 2 * v * s

def checkCertifiedExponentAndRecord : Bool :=
  let logX_lo := ratLogPosLower4 cert_x
  let negLogT_hi := ratNegLogUpper8 cert_t
  Q.ltB (Q.ofInt 1) cert_x
  && Q.ltB (Q.ofInt 0) cert_t
  && Q.ltB cert_t (Q.ofInt 1)
  && Q.ltB prior_a cert_a
  && Q.ltB (cert_a * negLogT_hi) (Q.ofInt 2 * logX_lo)

theorem certified_exponent_strictly_positive :
    checkCertifiedExponentAndRecord = true := by
  sorry

theorem arithmetic_capacity_and_margin_exact :
    (2729 : Int) * 1000000 - 265988 * 10000 = 69120000
    ∧ (2 : Nat) * 43071030 - 1 = 86142059
    ∧ (86142059 : Nat) < 500000000
    ∧ (9 : Nat) * (2 ^ 48) * (2 ^ 60) < 2 ^ 128
    ∧ (2 : Nat) + 31 * 37 + 48 < 1536 := by
  sorry

end C91aBoundsCore
