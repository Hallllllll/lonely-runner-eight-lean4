"""Reconstruct lookup code and independent prefix checks from numerator masks."""
import csv
from pathlib import Path

rows={}
for rec in csv.DictReader(Path('logs/masks.tsv').open(),delimiter='\t'):
    rows.setdefault(int(rec['denom']),[]).append(int(rec['mask']))
def tree(a,lo,hi):
    if lo+1==hi:return f'(nat_lit {a[lo]})'
    mid=(lo+hi)//2
    return f'(if Nat.ble x (nat_lit {mid-1}) then {tree(a,lo,mid)} else {tree(a,mid,hi)})'
prefix='-- SPDX-License-Identifier: Apache-2.0\n'
body=prefix+'import SevenCheck\n\nnamespace LonelyRunner.Seven\n\nset_option maxRecDepth 16384\nset_option maxHeartbeats 0\n'
for d,a in rows.items():
    assert len(a)==d
    body+=f'\ndef row{d} (x : Nat) : Nat :=\n  {tree(a,0,d)}\n'
body+='\ndef rows (d : Nat) : Nat → Nat :=\n  if d = 31 then row31 else if d = 62 then row62 else if d = 124 then row124 else row248\n'
for d in rows:
    body+=f'\ntheorem rows{d} : RowOK rows {d} := by\n  unfold RowOK Good\n  decide\n'
body+='\nend LonelyRunner.Seven\n'
Path('SevenTables.lean').write_text(body)
body=prefix+'import SevenTables\n\nnamespace LonelyRunner.Seven\n\nset_option maxRecDepth 32768\nset_option maxHeartbeats 0\n'
for a in range(1,16):
    body+=f'\ntheorem prefix{a} : sortedCheck 6 {a} (fun xs => gridCheck rows ({a}::xs)) = true := by decide\n'
body+='\nend LonelyRunner.Seven\n'
Path('SevenCases.lean').write_text(body)
