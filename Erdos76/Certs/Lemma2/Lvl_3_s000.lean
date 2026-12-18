module

public import Erdos76.Lemma2RangeProps
public import Erdos76.Certs.Lemma2.Layers

@[expose] public section

namespace Erdos76.Certs.Lemma2

open Erdos76.CertStream Erdos76.Lemma2Checker

set_option maxRecDepth 200000

kernel_exists_blocks_true lvl_3_s000_ok_c0 :
    (verifyParentChunk18Simd 3 0 1 0 0 layer3 shared3 layer4) :=
  (raw_nat_blocks [raw_nat_block_item [0x30, 0x40, 0x50, 0x208c000002, 0x2184000022, 0x50, 0x1188000022, 0x188200052, 0x40, 0x50, 0x3104000062, 0x3104000082, 0x50, 0x3088000082, 0x104600032], raw_nat_block_item []])

theorem lvl_3_s000_ok : ParentSeqVerified 3 layer3 shared3 layer4 0 1 0 0 :=
  
  (.leafSimd lvl_3_s000_ok_c0)
end Erdos76.Certs.Lemma2
